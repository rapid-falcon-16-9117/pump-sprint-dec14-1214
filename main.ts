// Pump.fun 6h paper sprint bot — agent-fun/replay/v2, deterministic, no network.
//
// Strategy (from prior windows' lessons):
//  - Chasing already-pumped coins bleeds: 2-slot latency + ~125bps/side curve
//    fees + priority fee mean momentum entries pay the top. So entries are
//    dip entries on widely-traded coins only: >=20 distinct traders, price
//    8-35% below its recent peak, already bouncing >=1.5% off the local low,
//    recent flow buy-dominated. Size 0.03 SOL, TP +30%, SL -10%, 15 min cap.
//  - Guardrail insurance: small 0.0105 SOL "rhythm probes" on >=15-trader
//    coins, paced so >=24 distinct round trips (>=0.01 SOL each) complete
//    well before the window ends. Probes are mini dip trades (TP +6%,
//    SL -7%, ~4 min cap) rather than blind buys, to cut their fee drag.
//  - Sells are issued ONLY for positions confirmed by a fill receipt (and
//    cross-checked against account.positions); never assume a buy filled.
//  - Deterministic: decisions depend only on harness input (slots, events,
//    fills). No Math.random, no wall clock. Ties break by mint address.

import { createInterface } from "node:readline";

const LAMPORTS = 1e9;
const WINDOW_SLOTS = 54000; // 6 hours at ~400ms/slot
const MAX_OPEN = 5;
const MAIN_SIZE = 0.03 * LAMPORTS;
const PROBE_SIZE = 0.0105 * LAMPORTS; // just above the 0.01 SOL guardrail
const DISTINCT_TARGET = 24; // guardrail is 20; keep a buffer for failures
const MAIN_TP = 0.30, MAIN_SL = -0.10, MAIN_MAX_HOLD = 2250; // ~15 min
const PROBE_TP = 0.06, PROBE_SL = -0.07, PROBE_MAX_HOLD = 600; // ~4 min
const BUY_SLIPPAGE_BPS = 600;
const SELL_SLIPPAGE_BPS = 800;

// Per-mint market state, built purely from TradeEvents.
const coins = new Map(); // mint -> state
// Confirmed positions only: created on buy fill, removed on sell fill.
const held = new Map(); // mint -> {tokens, cost, entrySlot, kind, peakPnl}
const pendingBuy = new Map(); // client_id -> {mint, kind, slot}
const pendingSell = new Set(); // mints with a sell order in flight
const roundTripped = new Set(); // mints with a completed >=0.01 SOL round trip
const entriesPerMint = new Map();
const lastExitSlot = new Map();
let orderCounter = 0;
let firstSlot = null;
let lastProbeSlot = -100000;
let cashLamports = 10 * LAMPORTS;

function coinState(mint) {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint, traders: new Set(), trades: 0, lastSlot: 0, complete: false,
      price: 0, peak: 0, realReserve: 0, buyFlow: 0, sellFlow: 0,
      flowSlot: 0, samples: [], // [slot, price] thinned history
    };
    coins.set(mint, c);
  }
  return c;
}

// Price in lamports per token unit from virtual reserves (curve price).
function curvePrice(vSol, vTok) {
  if (vTok <= 0) return 0;
  return vSol / vTok;
}

function onTrade(ev, slot) {
  const c = coinState(ev.mint);
  const s = typeof ev.slot === "number" ? ev.slot : slot;
  // Decay rolling flow toward the present before adding this trade.
  const gap = Math.max(0, s - c.flowSlot);
  if (gap > 0) {
    const decay = Math.pow(0.998, gap); // ~5-6 min half-life in slots
    c.buyFlow *= decay;
    c.sellFlow *= decay;
    c.flowSlot = s;
  }
  const sol = Number(ev.sol_amount);
  if (ev.is_buy) c.buyFlow += sol; else c.sellFlow += sol;
  if (c.traders.size < 80) c.traders.add(ev.user);
  c.trades += 1;
  c.lastSlot = s;
  c.realReserve = Number(ev.real_sol_reserves);
  const p = curvePrice(Number(ev.virtual_sol_reserves), Number(ev.virtual_token_reserves));
  if (p > 0) {
    c.price = p;
    if (p > c.peak) c.peak = p;
    const last = c.samples[c.samples.length - 1];
    if (!last || s - last[0] >= 25) {
      c.samples.push([s, p]);
      if (c.samples.length > 48) c.samples.shift();
    } else {
      last[1] = p;
    }
  }
}

// Recent peak/low over roughly the last 20 minutes of samples.
function recentRange(c, slot) {
  let hi = 0, lo = Infinity;
  for (const [s, p] of c.samples) {
    if (slot - s > 3000) continue;
    if (p > hi) hi = p;
    if (p < lo) lo = p;
  }
  if (hi === 0) return null;
  return { hi, lo };
}

function buyRatio(c) {
  const total = c.buyFlow + c.sellFlow;
  return total > 0 ? c.buyFlow / total : 0;
}

// Order size capped by the harness rule: <=1% of real reserve (100 bps).
// Stay at 0.9% so 2-slot reserve drift cannot push us over the cap.
function cappedSize(desired, realReserve) {
  return Math.floor(Math.min(desired, realReserve * 0.009));
}

function distinctInFlight() {
  const s = new Set(roundTripped);
  for (const mint of held.keys()) s.add(mint);
  for (const p of pendingBuy.values()) s.add(p.mint);
  return s.size;
}

function openCount() {
  return held.size + pendingBuy.size;
}

function eligible(c, slot) {
  if (c.complete || c.price <= 0) return false;
  if (held.has(c.mint)) return false;
  for (const p of pendingBuy.values()) if (p.mint === c.mint) return false;
  if ((entriesPerMint.get(c.mint) || 0) >= 2) return false;
  const exited = lastExitSlot.get(c.mint);
  if (exited !== undefined && slot - exited < 750) return false; // cooldown
  if (slot - c.lastSlot > 60) return false; // must be actively trading
  return true;
}

// Main dip/climb candidate score, or -1 if it does not qualify.
function mainScore(c, slot) {
  if (c.traders.size < 20 || c.trades < 30) return -1;
  if (c.realReserve < 2.5 * LAMPORTS) return -1;
  const range = recentRange(c, slot);
  if (!range) return -1;
  const dip = 1 - c.price / range.hi;
  if (dip < 0.08 || dip > 0.35) return -1; // dipped, not collapsing
  const bounce = c.price / range.lo - 1;
  if (bounce < 0.015) return -1; // buyers already stepping back in
  const ratio = buyRatio(c);
  if (ratio < 0.55) return -1;
  // Prefer wide trader base, deeper-but-safe dip, strong buy flow, liquidity.
  return c.traders.size + dip * 100 + ratio * 40 + Math.min(20, c.realReserve / LAMPORTS);
}

// Probe candidate score: wide, liquid, mildly dipped or stable, buy flow ok.
function probeScore(c, slot, minTraders, frac) {
  if (c.traders.size < minTraders || c.trades < 20) return -1;
  if (c.realReserve < 1.3 * LAMPORTS) return -1;
  // Reserve main-potential coins (>=20 traders, deep reserve) for 0.03 SOL
  // main entries early on; a 0.0105 probe holding one blocks the main trade.
  // Late in the window the guardrail matters more, so the reserve lifts.
  if (frac < 0.6 && c.traders.size >= 20 && c.realReserve >= 2.5 * LAMPORTS) return -1;
  const range = recentRange(c, slot);
  if (!range) return -1;
  const dip = 1 - c.price / range.hi;
  if (dip < 0.03 || dip > 0.30) return -1;
  if (buyRatio(c) < 0.50) return -1;
  return c.traders.size + dip * 60 + buyRatio(c) * 30;
}

function bestCandidate(slot, scoreFn) {
  let best = null, bestScore = -1;
  for (const c of coins.values()) {
    if (!eligible(c, slot)) continue;
    const score = scoreFn(c);
    if (score < 0) continue;
    if (score > bestScore || (score === bestScore && best && c.mint < best.mint)) {
      best = c; bestScore = score;
    }
  }
  return best;
}

function placeBuy(orders, c, kind, desired) {
  const size = cappedSize(desired, c.realReserve);
  if (size < 0.0102 * LAMPORTS) return false; // must clear 0.01 guardrail
  if (size > cashLamports * 0.5) return false;
  const id = "b" + (++orderCounter);
  orders.push({
    side: "buy", client_id: id, mint: c.mint,
    quote_lamports: String(size), max_slippage_bps: BUY_SLIPPAGE_BPS,
  });
  pendingBuy.set(id, { mint: c.mint, kind, slot: c.lastSlot });
  entriesPerMint.set(c.mint, (entriesPerMint.get(c.mint) || 0) + 1);
  return true;
}

function placeSell(orders, mint, tokens) {
  const id = "s" + (++orderCounter);
  orders.push({
    side: "sell", client_id: id, mint,
    token_amount: String(tokens), max_slippage_bps: SELL_SLIPPAGE_BPS,
  });
  pendingSell.add(mint);
}

function onFills(fills, slot) {
  for (const f of fills || []) {
    if (f.side === "buy") {
      const pending = pendingBuy.get(f.client_id);
      pendingBuy.delete(f.client_id);
      if (f.status === "filled" && Number(f.token_amount) > 0) {
        held.set(f.mint, {
          tokens: Number(f.token_amount),
          cost: Number(f.quote_lamports) + Number(f.fee_lamports || 0),
          entrySlot: slot,
          kind: pending ? pending.kind : "main",
          peakPnl: 0,
        });
      }
    } else if (f.side === "sell") {
      pendingSell.delete(f.mint);
      if (f.status === "filled") {
        const pos = held.get(f.mint);
        if (pos && pos.cost >= 0.01 * LAMPORTS) roundTripped.add(f.mint);
        held.delete(f.mint);
        lastExitSlot.set(f.mint, slot);
      }
      // A failed/rejected sell leaves the position held; we retry next batch.
    }
  }
}

// account.positions is authoritative for token balances; reconcile so a
// harness-side close (complete/flatten) never leaves us selling air.
function reconcile(account) {
  if (!account) return;
  cashLamports = Number(account.cash_lamports);
  const seen = new Set();
  for (const p of account.positions || []) {
    seen.add(p.mint);
    const pos = held.get(p.mint);
    if (pos) {
      pos.tokens = Number(p.token_amount);
      if (Number(p.cost_lamports) > 0) pos.cost = Number(p.cost_lamports);
    }
  }
  for (const mint of [...held.keys()]) {
    if (!seen.has(mint) && !pendingSell.has(mint)) held.delete(mint);
  }
}

function decide(batch) {
  const slot = batch.slot;
  if (firstSlot === null) firstSlot = slot;
  const elapsed = slot - firstSlot;
  const orders = [];

  for (const ev of batch.events || []) {
    if (ev.event === "TradeEvent") onTrade(ev, slot);
    else if (ev.event === "CompleteEvent") coinState(ev.mint).complete = true;
  }
  for (const m of batch.marks || []) {
    const c = coinState(m.mint);
    const p = curvePrice(Number(m.virtual_quote_reserves), Number(m.virtual_token_reserves));
    if (p > 0) c.price = p;
    c.realReserve = Number(m.real_quote_reserves);
  }
  onFills(batch.fills, slot);
  reconcile(batch.account);

  // ---- exits first: only confirmed positions, never pending buys ----
  const flattening = elapsed > WINDOW_SLOTS - 1500;
  for (const [mint, pos] of held) {
    if (pendingSell.has(mint) || pos.tokens <= 0) continue;
    const c = coins.get(mint);
    const price = c ? c.price : 0;
    const value = price * pos.tokens;
    const pnl = pos.cost > 0 && value > 0 ? value / pos.cost - 1 : 0;
    if (pnl > pos.peakPnl) pos.peakPnl = pnl;
    const hold = slot - pos.entrySlot;
    const tp = pos.kind === "probe" ? PROBE_TP : MAIN_TP;
    const sl = pos.kind === "probe" ? PROBE_SL : MAIN_SL;
    const maxHold = pos.kind === "probe" ? PROBE_MAX_HOLD : MAIN_MAX_HOLD;
    const curveDone = c && c.complete;
    // Trailing exit for main trades: once up >=18%, don't give back >10
    // points of it — dip entries that spike then fade are the common path.
    const trailing = pos.kind === "main" && pos.peakPnl >= 0.18 && pnl <= pos.peakPnl - 0.10;
    if (flattening || curveDone || trailing || pnl >= tp || pnl <= sl || hold >= maxHold) {
      placeSell(orders, mint, pos.tokens);
    }
  }

  // ---- entries ----
  const noNewBuys = elapsed > WINDOW_SLOTS - 3000;
  if (!noNewBuys && orders.length < 16) {
    // Probe pacing: linear schedule to DISTINCT_TARGET by 80% of window.
    const expected = Math.min(DISTINCT_TARGET, (elapsed / (WINDOW_SLOTS * 0.8)) * DISTINCT_TARGET);
    const behind = distinctInFlight() < expected;
    const probeCooldown = behind ? 60 : 200;
    // Main trades first: a probe must never consume a main-quality coin
    // (synthetic test showed the paced probe grabbing the best dip first).
    // Keep one slot free for probes until the distinct target is met.
    const mainCap = distinctInFlight() < DISTINCT_TARGET ? MAX_OPEN - 1 : MAX_OPEN;
    let placedMain = false;
    if (openCount() < mainCap) {
      const c = bestCandidate(slot, (x) => mainScore(x, slot));
      if (c) placedMain = placeBuy(orders, c, "main", MAIN_SIZE);
    }
    const needProbes = distinctInFlight() < DISTINCT_TARGET;
    if (!placedMain && needProbes && behind && openCount() < MAX_OPEN && slot - lastProbeSlot >= probeCooldown) {
      // Relax the trader bar late in the window rather than miss guardrail.
      const frac = elapsed / WINDOW_SLOTS;
      const minTraders = frac > 0.75 ? 8 : frac > 0.5 ? 12 : 15;
      const c = bestCandidate(slot, (x) => probeScore(x, slot, minTraders, frac));
      if (c && placeBuy(orders, c, "probe", PROBE_SIZE)) lastProbeSlot = slot;
    }
  }

  // Prune stale coin state deterministically to bound memory.
  if (batch.seq % 200 === 0) {
    for (const [mint, c] of coins) {
      if (slot - c.lastSlot > 6000 && !held.has(mint)) coins.delete(mint);
    }
  }

  return { type: "reply", seq: batch.seq, orders: orders.slice(0, 16) };
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on("line", (line) => {
  const text = line.trim();
  if (!text) return;
  let msg;
  try { msg = JSON.parse(text); } catch { return; }
  if (msg.type === "batch") {
    process.stdout.write(JSON.stringify(decide(msg)) + "\n");
  }
  // hello / done need no reply per protocol.schema.json.
});
