#!/usr/bin/env python3
"""
probe_deficitS_scan.py  --  Rule 30 center-outward pool refinement:
does deficit S track K, P, or the number of splits?

Separate diagnostic. It reads nothing from, and writes nothing to, any README,
EC ledger or bench file. All output goes to ./out/ next to this script.

Pipeline
  0. Build the single-seed Rule 30 space-time grid (exact, no boundary effects).
  1. Structural calibration: cell(14,-3) = True (proved in the module),
     light-cone zeros, both cone edges = 1.
  2. Trace calibration: re-run the refinement exactly as in the replicated
     PowerShell trace (column -(w+1) at width w, keep TRUE iff #F <= #T) and
     require all 14 recorded rows (U, j*, first_1_W, last pair, u-j*) to match.
     Any mismatch aborts the run (no analysis on an uncalibrated simulator).
  3. Observables per row, including both readings of the deficit.
  4. Correlation scan: every observable x every parameter, Pearson, Spearman,
     Kendall tau-b, seeded permutation p-values, leave-one-out range,
     Bonferroni threshold, plus the two deconfounded slices.
  5. Agitation:
       A1 tie rule flipped (keep FALSE on ties),
       A2 iid fair-bit null (same refinement, bits replaced by coin flips),
       A3 extended grid (t0 40..80, P 3..12, K in {4,8,16}).
  6. Error-connector probe: every deviation found (calibration mismatch,
     tie-sensitivity, a relation that holds on 14 rows but fails on the grid,
     a value outside the null band) is logged as a candidate connector with a
     kill criterion.

Definitions (as pinned by Cline in the bench, read from the screenshots):
  pool(t0,P,K)  = [t0, t0+P, ..., t0+(K-1)P],  U = t0+(K-1)P
  collapseWidth = least W with |refinePoolSteps 0 W pool| = 1   (= j*+1)
  survivor      = the unique element of that singleton
  deficit (U)   = U - (larger element of the last pair)
Deficit S is NOT given in any material available to this run. It is computed
here under an explicit, labelled reading:
  deficitS_time = U - survivor          (time units)
  deficitS_idx  = (U - survivor) / P    (candidates below the top of the pool)
Swap deficit_S() below if the pinned definition differs.

Usage:  python3 probe_deficitS_scan.py [--perms N] [--null-reps N] [--seed S]
Pure Python 3, no third-party packages.
"""

import argparse
import itertools
import json
import math
import os
import random
import sys
from datetime import datetime, timezone

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "out")

# --------------------------------------------------------------------------
# Recorded table (README of scratch/slack_horizon_sharpness_20261103_v1,
# independently replicated 14/14 by Cline, AUDIT.md SA6).
# (t0, P, K, U, jstar, first_1_W, pair_lo, pair_hi, u_minus_jstar)
# --------------------------------------------------------------------------
RECORDED = [
    (54, 3, 4, 63, 1, 2, 57, 60, 59),
    (54, 3, 8, 75, 2, 3, 60, 75, 73),
    (54, 3, 16, 99, 7, 8, 63, 90, 83),
    (54, 4, 4, 66, 2, 3, 54, 66, 64),
    (54, 4, 8, 82, 4, 5, 66, 74, 70),
    (54, 5, 4, 69, 6, 7, 59, 69, 63),
    (54, 5, 8, 89, 6, 7, 59, 69, 63),
    (54, 6, 8, 96, 4, 5, 66, 96, 92),
    (54, 7, 8, 103, 7, 8, 75, 89, 82),
    (54, 8, 8, 110, 5, 6, 86, 110, 105),
    (54, 10, 8, 124, 4, 5, 74, 104, 100),
    (54, 12, 8, 138, 3, 4, 66, 102, 99),
    (60, 3, 8, 81, 2, 3, 60, 75, 73),
    (75, 5, 8, 110, 4, 5, 85, 95, 91),
]


# --------------------------------------------------------------------------
# 0. Rule 30 grid
# --------------------------------------------------------------------------
class Rule30:
    """Single seed at x=0, t=0. cell(t, x) for |x| <= t, 0 outside the cone."""

    def __init__(self, tmax):
        self.tmax = tmax
        self.rows = [{0: 1}]
        for t in range(tmax):
            prev = self.rows[-1]
            nxt = {}
            for x in range(-(t + 1), t + 2):
                l = prev.get(x - 1, 0)
                c = prev.get(x, 0)
                r = prev.get(x + 1, 0)
                nxt[x] = l ^ (c | r)
            self.rows.append(nxt)

    def cell(self, t, x):
        if t < 0 or t > self.tmax:
            raise IndexError(f"t={t} outside built grid 0..{self.tmax}")
        return self.rows[t].get(x, 0)


# --------------------------------------------------------------------------
# 2. Refinement trace (mirrors the replicated PowerShell Tr function)
# --------------------------------------------------------------------------
def trace(bit, t0, P, K, keep_true_on_tie=True, max_w=130):
    """bit(s, x) -> 0/1. Returns dict of the trace and per-step log."""
    pool = [t0 + j * P for j in range(K)]
    U = pool[-1]
    steps = []
    jstar, pair = -1, None
    w = 0
    while len(pool) > 1 and w <= max_w:
        x = -(w + 1)
        bits = [bit(s, x) for s in pool]
        nt = sum(bits)
        nf = len(bits) - nt
        tie = nt == nf
        keep_true = (nf < nt) or (tie and keep_true_on_tie)
        new = [s for s, b in zip(pool, bits) if b == (1 if keep_true else 0)]
        steps.append({"w": w, "col": x, "pool": pool[:], "bits": bits,
                      "nT": nt, "nF": nf, "tie": tie,
                      "keep": "T" if keep_true else "F", "next": new[:]})
        if len(pool) == 2 and len(new) == 1:
            jstar, pair = w, pool[:]
        pool = new
        w += 1
    if len(pool) != 1:
        return {"ok": False, "U": U, "steps": steps}
    survivor = pool[0]
    splits = sum(1 for s in steps if len(s["next"]) < len(s["pool"]))
    return {
        "ok": True, "t0": t0, "P": P, "K": K, "U": U,
        "jstar": jstar, "first_1_W": jstar + 1,
        "pair": pair, "u": pair[1] if pair else None,
        "survivor": survivor, "steps": steps,
        "splits": splits,
        "widths_used": len(steps),
        "null_steps": len(steps) - splits,
        "ties": sum(1 for s in steps if s["tie"]),
        "keepF_steps": sum(1 for s in steps if s["keep"] == "F"),
    }


def deficit_U(tr):
    return tr["U"] - tr["u"]


def deficit_S(tr):
    """READING, not a pinned definition: U - survivor (time units)."""
    return tr["U"] - tr["survivor"]


def observables(tr):
    P, K = tr["P"], tr["K"]
    lg = math.ceil(math.log2(K))
    dS = deficit_S(tr)
    return {
        "t0": tr["t0"], "P": P, "K": K, "U": tr["U"],
        "jstar": tr["jstar"], "first_1_W": tr["first_1_W"],
        "pair": tr["pair"], "u": tr["u"], "survivor": tr["survivor"],
        "deficitU": deficit_U(tr),
        "deficitS_time": dS,
        "deficitS_idx": dS // P,
        # range control: deficitS_idx lives in 0..K-1, so its scale grows with K
        # by construction. The normalised form removes that built-in K-dependence.
        "deficitS_norm": (dS // P) / (K - 1),
        "survivor_rank_from_bottom": (tr["survivor"] - tr["t0"]) // P,
        "survivor_is_pair_hi": int(tr["survivor"] == tr["u"]),
        "splits": tr["splits"], "null_steps": tr["null_steps"],
        "ties": tr["ties"], "keepF_steps": tr["keepF_steps"],
        "ceil_log2_K": lg, "excess_splits": tr["splits"] - lg,
        "excess_width": tr["first_1_W"] - lg,
    }


# --------------------------------------------------------------------------
# Statistics (pure Python)
# --------------------------------------------------------------------------
def ranks(v):
    idx = sorted(range(len(v)), key=lambda i: v[i])
    r = [0.0] * len(v)
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and v[idx[j + 1]] == v[idx[i]]:
            j += 1
        avg = (i + j) / 2 + 1
        for k in range(i, j + 1):
            r[idx[k]] = avg
        i = j + 1
    return r


def pearson(x, y):
    n = len(x)
    mx, my = sum(x) / n, sum(y) / n
    sxy = sum((a - mx) * (b - my) for a, b in zip(x, y))
    sxx = sum((a - mx) ** 2 for a in x)
    syy = sum((b - my) ** 2 for b in y)
    if sxx == 0 or syy == 0:
        return float("nan")
    return sxy / math.sqrt(sxx * syy)


def spearman(x, y):
    return pearson(ranks(x), ranks(y))


def kendall_b(x, y):
    n = len(x)
    nc = nd = tx = ty = 0
    for i in range(n):
        for j in range(i + 1, n):
            dx = (x[i] > x[j]) - (x[i] < x[j])
            dy = (y[i] > y[j]) - (y[i] < y[j])
            if dx == 0 and dy == 0:
                continue
            if dx == 0:
                tx += 1
            elif dy == 0:
                ty += 1
            elif dx == dy:
                nc += 1
            else:
                nd += 1
    den = math.sqrt((nc + nd + tx) * (nc + nd + ty))
    return float("nan") if den == 0 else (nc - nd) / den


def perm_p(x, y, stat, n_perm, rng):
    """Two-sided permutation p-value, exact when n! <= n_perm."""
    obs = stat(x, y)
    if math.isnan(obs):
        return obs, float("nan"), "degenerate"
    n = len(x)
    if math.factorial(n) <= n_perm:
        hits = tot = 0
        for perm in itertools.permutations(y):
            s = stat(x, list(perm))
            tot += 1
            if abs(s) >= abs(obs) - 1e-12:
                hits += 1
        return obs, hits / tot, "exact"
    hits = 0
    yy = list(y)
    for _ in range(n_perm):
        rng.shuffle(yy)
        if abs(stat(x, yy)) >= abs(obs) - 1e-12:
            hits += 1
    return obs, (hits + 1) / (n_perm + 1), f"monte-carlo({n_perm})"


def loo_range(x, y, stat):
    vals = []
    for i in range(len(x)):
        xs = x[:i] + x[i + 1:]
        ys = y[:i] + y[i + 1:]
        v = stat(xs, ys)
        if not math.isnan(v):
            vals.append(v)
    return (min(vals), max(vals)) if vals else (float("nan"), float("nan"))


def scan(rows, ys, xs, n_perm, rng, label):
    out = []
    for yname in ys:
        for xname in xs:
            x = [r[xname] for r in rows]
            y = [r[yname] for r in rows]
            rec = {"slice": label, "n": len(rows), "y": yname, "x": xname}
            for sname, f in (("pearson", pearson), ("spearman", spearman),
                             ("kendall_b", kendall_b)):
                obs, p, mode = perm_p(x, y, f, n_perm, rng)
                rec[sname] = obs
                rec[sname + "_p"] = p
                rec["p_mode"] = mode
            lo, hi = loo_range(x, y, spearman)
            rec["spearman_loo_min"], rec["spearman_loo_max"] = lo, hi
            rec["loo_sign_stable"] = (not math.isnan(lo)) and (lo > 0 or hi < 0)
            out.append(rec)
    return out


def fmt(v, nd=3):
    if isinstance(v, float):
        return "nan" if math.isnan(v) else f"{v:+.{nd}f}"
    return str(v)


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--perms", type=int, default=20000)
    ap.add_argument("--null-reps", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20261103)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    os.makedirs(OUT, exist_ok=True)
    log_lines = []

    def log(s=""):
        print(s)
        log_lines.append(s)

    connectors = []

    def connector(cid, what, evidence, kill):
        connectors.append({"id": cid, "deviation": what,
                           "evidence": evidence, "kill_criterion": kill})

    log(f"run_utc={datetime.now(timezone.utc).isoformat()} seed={a.seed} "
        f"perms={a.perms} null_reps={a.null_reps} python={sys.version.split()[0]}")

    # ---- 0/1 grid + structural calibration --------------------------------
    TMAX = 260
    g = Rule30(TMAX)
    cal = {
        "cell(14,-3)==1": g.cell(14, -3) == 1,
        "left edge cell(t,-t)==1 for t<=TMAX": all(g.cell(t, -t) == 1 for t in range(TMAX + 1)),
        "right edge cell(t,t)==1 for t<=TMAX": all(g.cell(t, t) == 1 for t in range(TMAX + 1)),
        "outside cone == 0": all(g.cell(t, t + 1) == 0 and g.cell(t, -t - 1) == 0 for t in range(TMAX + 1)),
    }
    log("\n[1] structural calibration")
    for k, v in cal.items():
        log(f"  {k}: {v}")
    if not all(cal.values()):
        log("ABORT: structural calibration failed")
        sys.exit(2)

    bit = g.cell

    # ---- 2. trace calibration ---------------------------------------------
    log("\n[2] trace calibration against the 14 recorded rows")
    traces, rows, mism = [], [], []
    for rec in RECORDED:
        t0, P, K, U, js, f1, lo, hi, uj = rec
        tr = trace(bit, t0, P, K)
        got = (tr["t0"], tr["P"], tr["K"], tr["U"], tr["jstar"], tr["first_1_W"],
               tr["pair"][0], tr["pair"][1], tr["u"] - tr["jstar"])
        ok = got == rec
        log(f"  t0={t0:3d} P={P:2d} K={K:2d}  recorded={rec[3:]}  got={got[3:]}  {'OK' if ok else 'MISMATCH'}")
        if not ok:
            mism.append({"recorded": rec, "got": got})
        traces.append(tr)
        rows.append(observables(tr))
    if mism:
        connector("EC-CAL-MISMATCH", "simulator disagrees with recorded table",
                  mism, "any analysis run before the mismatch is explained")
        log(f"ABORT: {len(mism)} calibration mismatches")
        json.dump({"mismatches": mism}, open(os.path.join(OUT, "calibration_fail.json"), "w"), indent=1)
        sys.exit(3)
    log("  14/14 rows reproduce exactly.")

    # ---- per-step trace log -------------------------------------------------
    with open(os.path.join(OUT, "traces_14.txt"), "w") as fh:
        for tr in traces:
            fh.write(f"t0={tr['t0']} P={tr['P']} K={tr['K']} U={tr['U']}\n")
            for s in tr["steps"]:
                fh.write(f"  W={s['w']} col={s['col']} pool={s['pool']} bits={s['bits']} "
                         f"#T={s['nT']} #F={s['nF']} tie={s['tie']} keep={s['keep']} -> {s['next']}\n")
            fh.write(f"  survivor={tr['survivor']} splits={tr['splits']} widths={tr['widths_used']}\n\n")

    # ---- 3. observables table ----------------------------------------------
    log("\n[3] observables (deficitS_* is the labelled reading U - survivor)")
    hdr = ["t0", "P", "K", "U", "survivor", "u", "deficitU", "deficitS_time",
           "deficitS_idx", "first_1_W", "splits", "null_steps", "ties", "keepF_steps",
           "excess_splits"]
    log("  " + " ".join(f"{h:>13s}" for h in hdr))
    for r in rows:
        log("  " + " ".join(f"{str(r[h]):>13s}" for h in hdr))

    # ---- lower-bound sanity: splits >= ceil(log2 K) --------------------------
    lb_ok = all(r["splits"] >= r["ceil_log2_K"] for r in rows)
    log(f"\n  majority keeps >= half each split, so splits >= ceil(log2 K): holds in all rows = {lb_ok}")

    # ---- 4. correlation scan -----------------------------------------------
    log("\n[4] correlation scan")
    YS = ["deficitS_time", "deficitS_idx", "deficitS_norm"]
    XS = ["K", "P", "splits", "first_1_W", "t0"]
    res = scan(rows, YS, XS, a.perms, rng, "all14")
    slice_P = [r for r in rows if r["t0"] == 54 and r["K"] == 8]
    res += scan(slice_P, YS, ["P", "splits"], a.perms, rng, "t0=54,K=8 (P varies)")
    slice_K = [r for r in rows if r["t0"] == 54 and r["P"] in (3, 4, 5)]
    res += scan(slice_K, YS, ["K", "splits"], a.perms, rng, "t0=54,P in 3..5 (K varies)")
    # the U-deficit for contrast (it is NOT the target)
    res += scan(rows, ["deficitU"], ["K", "P", "splits"], a.perms, rng, "all14 contrast: deficitU")
    n_tests = sum(1 for r in res if not r["slice"].startswith("all14 contrast"))
    bonf = 0.05 / n_tests
    log(f"  tests (excluding contrast) = {n_tests}; Bonferroni alpha = {bonf:.4f}")
    log(f"  {'slice':32s} {'y':14s} {'x':10s} {'pearson':>8s} {'p':>7s} {'spear':>8s} {'p':>7s} {'kendall':>8s} {'p':>7s}  loo-spearman      stable")
    for r in res:
        log(f"  {r['slice']:32s} {r['y']:14s} {r['x']:10s} {fmt(r['pearson']):>8s} {r['pearson_p']:7.4f} "
            f"{fmt(r['spearman']):>8s} {r['spearman_p']:7.4f} {fmt(r['kendall_b']):>8s} {r['kendall_b_p']:7.4f}  "
            f"[{fmt(r['spearman_loo_min'])},{fmt(r['spearman_loo_max'])}] {r['loo_sign_stable']}")

    # ---- 5. agitation ----------------------------------------------------------
    log("\n[5] agitation")
    # A1 tie flip
    log("  A1 tie rule flipped (keep FALSE on ties)")
    flip_rows, n_changed = [], 0
    for r0 in rows:
        trf = trace(bit, r0["t0"], r0["P"], r0["K"], keep_true_on_tie=False)
        rf = observables(trf)
        flip_rows.append(rf)
        ch = rf["survivor"] != r0["survivor"]
        n_changed += ch
        log(f"    t0={r0['t0']:3d} P={r0['P']:2d} K={r0['K']:2d} survivor {r0['survivor']}->{rf['survivor']} "
            f"deficitS_idx {r0['deficitS_idx']}->{rf['deficitS_idx']} splits {r0['splits']}->{rf['splits']}"
            f"{'  CHANGED' if ch else ''}")
    log(f"    survivor changed in {n_changed}/14 rows")
    flip_scan = scan(flip_rows, ["deficitS_idx"], ["K", "P", "splits"], a.perms, rng, "A1 tie-flipped")
    for r in flip_scan:
        log(f"    tie-flipped deficitS_idx~{r['x']}: spearman {fmt(r['spearman'])} p={r['spearman_p']:.4f}")
    if n_changed:
        connector("EC-TIE-OPERATOR",
                  f"survivor identity (hence deficit S) depends on the tie operator in {n_changed}/14 rows",
                  [(r0["t0"], r0["P"], r0["K"], r0["survivor"], rf["survivor"])
                   for r0, rf in zip(rows, flip_rows) if r0["survivor"] != rf["survivor"]],
                  "any deficit-S law stated without fixing the tie rule")

    # A2 iid null
    log(f"  A2 iid fair-bit null, {a.null_reps} replicates per row")
    null_rows_rho = {x: [] for x in ("K", "P", "splits")}
    band = []
    per_row_null = [[] for _ in rows]
    for rep in range(a.null_reps):
        cache = {}

        def nb(s, x):
            key = (s, x)
            if key not in cache:
                cache[key] = rng.getrandbits(1)
            return cache[key]
        nrows = []
        for i, r0 in enumerate(rows):
            trn = trace(nb, r0["t0"], r0["P"], r0["K"])
            o = observables(trn)
            nrows.append(o)
            per_row_null[i].append(o["deficitS_idx"])
        for x in null_rows_rho:
            null_rows_rho[x].append(spearman([n[x] for n in nrows], [n["deficitS_idx"] for n in nrows]))
    obs_rho = {x: spearman([r[x] for r in rows], [r["deficitS_idx"] for r in rows]) for x in null_rows_rho}
    null_summary = {}
    for x, vals in null_rows_rho.items():
        vals = [v for v in vals if not math.isnan(v)]
        p = (sum(1 for v in vals if abs(v) >= abs(obs_rho[x]) - 1e-12) + 1) / (len(vals) + 1)
        vs = sorted(vals)
        lo, hi = vs[int(0.025 * len(vs))], vs[int(0.975 * len(vs)) - 1]
        null_summary[x] = {"observed": obs_rho[x], "null_2.5%": lo, "null_97.5%": hi, "p_vs_null": p}
        log(f"    spearman(deficitS_idx,{x}) observed {fmt(obs_rho[x])}; iid-null 95% band [{fmt(lo)},{fmt(hi)}]; p={p:.4f}")
    for i, r0 in enumerate(rows):
        vs = per_row_null[i]
        frac_le = sum(1 for v in vs if v <= r0["deficitS_idx"]) / len(vs)
        frac_ge = sum(1 for v in vs if v >= r0["deficitS_idx"]) / len(vs)
        band.append({"row": (r0["t0"], r0["P"], r0["K"]), "obs": r0["deficitS_idx"],
                     "null_mean": sum(vs) / len(vs), "P(null<=obs)": frac_le, "P(null>=obs)": frac_ge})
    out_of_band = [b for b in band if min(b["P(null<=obs)"], b["P(null>=obs)"]) < 0.025]
    log(f"    rows whose deficitS_idx is outside the per-row iid 95% band: {len(out_of_band)}/14")
    for b in out_of_band:
        log(f"      {b}")

    # A3 extended grid
    log("  A3 extended grid t0=40..80, P=3..12, K in {4,8,16}")
    grid = []
    for t0 in range(40, 81):
        for P in range(3, 13):
            for K in (4, 8, 16):
                if t0 + (K - 1) * P > TMAX - 2:
                    continue
                trg = trace(bit, t0, P, K)
                if trg["ok"]:
                    grid.append(observables(trg))
    log(f"    configurations = {len(grid)}")
    grid_res = []
    for x in ("K", "P", "splits", "first_1_W", "t0"):
        for y in ("deficitS_idx", "deficitS_time", "deficitS_norm"):
            xv = [r[x] for r in grid]
            yv = [r[y] for r in grid]
            rho = spearman(xv, yv)
            # permutation p with fewer perms (large n)
            _, p, mode = perm_p(xv, yv, spearman, 2000, rng)
            grid_res.append({"x": x, "y": y, "spearman": rho, "p": p, "mode": mode})
            log(f"    grid spearman({y},{x}) = {fmt(rho)}  p={p:.4f} ({mode})")
    # mean deficitS_idx by K, compare with the null expectation (K-1)/2-ish
    for K in (4, 8, 16):
        sub = [r for r in grid if r["K"] == K]
        m = sum(r["deficitS_idx"] for r in sub) / len(sub)
        hist = [sum(1 for r in sub if r["deficitS_idx"] == d) for d in range(K)]
        log(f"    K={K:2d} n={len(sub):3d} mean deficitS_idx={m:.3f} (uniform rank would give {(K - 1) / 2:.1f}) hist={hist}")

    # A3b within fixed K: does the normalised deficit track P, splits, width, t0?
    log("  A3b within fixed K (removes the range artifact and the K confound)")
    within = []
    for K in (4, 8, 16):
        sub = [r for r in grid if r["K"] == K]
        for x in ("P", "splits", "first_1_W", "t0"):
            xv = [r[x] for r in sub]
            yv = [r["deficitS_idx"] for r in sub]
            rho, p, mode = perm_p(xv, yv, spearman, 2000, rng)
            within.append({"K": K, "x": x, "spearman": rho, "p": p, "n": len(sub)})
            log(f"    K={K:2d} n={len(sub)} spearman(deficitS_idx,{x}) = {fmt(rho)}  p={p:.4f}")

    # A3c uniformity of the survivor position per K (iid bits are exchangeable
    # across candidates, so the iid null predicts a uniform survivor position).
    log("  A3c survivor-position uniformity per K (chi-square, Monte Carlo p under uniform)")
    unif = []
    for K in (4, 8, 16):
        sub = [r for r in grid if r["K"] == K]
        n = len(sub)
        obs = [sum(1 for r in sub if r["deficitS_idx"] == d) for d in range(K)]
        e = n / K
        chi = sum((o - e) ** 2 / e for o in obs)
        hits = 0
        reps = 5000
        for _ in range(reps):
            c = [0] * K
            for _ in range(n):
                c[rng.randrange(K)] += 1
            if sum((o - e) ** 2 / e for o in c) >= chi - 1e-12:
                hits += 1
        p = (hits + 1) / (reps + 1)
        mean = sum(r["deficitS_idx"] for r in sub) / n
        unif.append({"K": K, "n": n, "chi2": chi, "df": K - 1, "p": p, "mean_idx": mean,
                     "uniform_mean": (K - 1) / 2})
        log(f"    K={K:2d} n={n} chi2={chi:.2f} df={K - 1} p={p:.4f} mean={mean:.3f} vs {(K - 1) / 2:.1f}")
        if p < 0.05:
            connector(f"EC-NONUNIFORM-K{K}",
                      f"survivor position is not uniform at K={K} on the grid (chi2={chi:.2f}, df={K - 1}, p={p:.4f}, "
                      f"mean deficitS_idx {mean:.3f} vs uniform {(K - 1) / 2:.1f}); grid rows share cells, so p is optimistic",
                      {"hist": obs}, f"modelling the K={K} survivor as an exchangeable (iid-like) draw")

    # ---- 6. error-connector probe: deviations between 14-row scan and grid ---
    log("\n[6] error-connector probe (deviations)")
    gmap = {(g_["x"], g_["y"]): g_ for g_ in grid_res}
    for r in res:
        if r["slice"] != "all14":
            continue
        gx = gmap.get((r["x"], r["y"]))
        if gx is None or math.isnan(r["spearman"]):
            continue
        small_sig = r["spearman_p"] < 0.05
        grid_sig = gx["p"] < 0.05
        sign_flip = (r["spearman"] * gx["spearman"] < 0) and abs(r["spearman"]) > 0.2
        if small_sig and (not grid_sig or sign_flip):
            connector(f"EC-SMALLN-{r['y']}-{r['x']}",
                      f"14-row spearman {r['spearman']:+.3f} (p={r['spearman_p']:.4f}) does not persist on the grid "
                      f"(spearman {gx['spearman']:+.3f}, p={gx['p']:.4f})",
                      {"small": r, "grid": gx},
                      f"any {r['y']}~{r['x']} law drawn from the 14 rows")
        elif sign_flip:
            connector(f"EC-SIGNFLIP-{r['y']}-{r['x']}",
                      f"sign of 14-row spearman ({r['spearman']:+.3f}) is opposite to grid ({gx['spearman']:+.3f})",
                      {"small": r, "grid": gx},
                      f"any monotone {r['y']}~{r['x']} reading of the 14 rows")
        elif grid_sig and not small_sig:
            note = ""
            if r["y"] != "deficitS_norm" and r["x"] in ("K", "splits", "first_1_W"):
                gn = gmap.get((r["x"], "deficitS_norm"))
                note = (f" [range check: deficitS_norm~{r['x']} on grid = {gn['spearman']:+.3f}, p={gn['p']:.4f}]"
                        if gn else "")
            connector(f"EC-HIDDEN-{r['y']}-{r['x']}",
                      f"invisible at n=14 (spearman {r['spearman']:+.3f}, p={r['spearman_p']:.4f}) but present on the grid "
                      f"(spearman {gx['spearman']:+.3f}, p={gx['p']:.4f}){note}",
                      {"small": r, "grid": gx},
                      f"the claim that {r['y']} does not track {r['x']}")
    for b in out_of_band:
        connector(f"EC-NULLBAND-{b['row']}",
                  "deficitS_idx outside the iid-bit 95% band for this row", b,
                  "treating this row's survivor as generic")
    if not connectors:
        log("  no deviations found")
    for c in connectors:
        log(f"  {c['id']}: {c['deviation']}  | kills: {c['kill_criterion']}")

    # ---- write outputs ---------------------------------------------------------
    json.dump({
        "meta": {"seed": a.seed, "perms": a.perms, "null_reps": a.null_reps,
                 "deficitS_reading": "U - survivor (time units); idx = (U - survivor)/P",
                 "tie_rule": "keep TRUE iff #F <= #T", "column_at_width_w": "-(w+1)"},
        "structural_calibration": cal,
        "rows": rows, "scan": res, "bonferroni_alpha": bonf,
        "agitation": {"tie_flip_rows": flip_rows, "tie_flip_changed": n_changed,
                      "tie_flip_scan": flip_scan, "iid_null": null_summary,
                      "iid_per_row": band, "grid_n": len(grid), "grid_scan": grid_res},
        "within_K": within, "uniformity": unif,
        "error_connectors": connectors,
    }, open(os.path.join(OUT, "results.json"), "w"), indent=1, default=str)
    with open(os.path.join(OUT, "grid.csv"), "w") as fh:
        keys = ["t0", "P", "K", "U", "survivor", "deficitU", "deficitS_time", "deficitS_idx",
                "first_1_W", "splits", "ties", "keepF_steps"]
        fh.write(",".join(keys) + "\n")
        for r in grid:
            fh.write(",".join(str(r[k]) for k in keys) + "\n")
    with open(os.path.join(OUT, "run.log"), "w") as fh:
        fh.write("\n".join(log_lines) + "\n")
    log(f"\nwrote {OUT}/run.log results.json traces_14.txt grid.csv")


if __name__ == "__main__":
    main()
