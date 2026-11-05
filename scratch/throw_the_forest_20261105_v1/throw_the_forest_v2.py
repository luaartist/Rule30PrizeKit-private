#!/usr/bin/env python3
"""
throw_the_forest_v2.py -- build up from the forest to the Rule 30 question, one level
at a time, reporting measurements instead of pass/fail.

v1 asked questions whose answers I already expected, then printed verdicts. This
version walks the same ladder Rule 30 sits on and reports numbers:

  L0  Is the ensemble's image finite?
  L1  Iterate it as a 1D map. Orbit periods?
  L2  Make it a CA on a ring. Centre column?
  L3  Threshold to binary. Now it IS a binary CA -- is its centre column periodic?
  L4  Rule-30-style statistics on that binary sequence: density, runs, 010 returns.
"""

import importlib.util, math, statistics, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CANDIDATES = [
    HERE / "models" / "grok_400_trees.py",
    HERE / "grok_400_trees.py",
    Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py"),
]
MODEL = next((p for p in CANDIDATES if p.is_file()), None)
if MODEL is None:
    print("model not found; looked in:")
    for p in CANDIDATES:
        print("   ", p)
    sys.exit(2)
print(f"model: {MODEL}  ({MODEL.stat().st_size} bytes)", flush=True)

t0 = time.time()
spec = importlib.util.spec_from_file_location("grok_400_trees", str(MODEL))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
print(f"imported in {time.time()-t0:.1f}s", flush=True)

NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
TREES = [getattr(mod, n) for n in NAMES]
print(f"resolved {len(TREES)} trees", flush=True)

def ensemble(feat):
    return sum(t(feat) for t in TREES) / len(TREES)

BASE = [0.5] * 100

print()
print("== L0. image cardinality ==")
t0 = time.time()
vals = set()
for k in (0, 4, 24, 46, 99):
    for i in range(-1000, 1001):
        f = list(BASE); f[k] = i / 1000.0
        vals.add(round(ensemble(f), 12))
print(f"  distinct ensemble outputs over the sweep: {len(vals)}   ({time.time()-t0:.1f}s)")
ks = sorted(vals)
print(f"  range [{ks[0]:.6f}, {ks[-1]:.6f}]")
gaps = [b - a for a, b in zip(ks, ks[1:])]
if gaps:
    print(f"  spacing: min {min(gaps):.10f}  max {max(gaps):.10f}  "
          f"median {statistics.median(gaps):.10f}")
    print(f"  min spacing / 1e-6 = {min(gaps)/1e-6:.4f}")
print()

print("== L1. iterate the ensemble as a 1D map ==")
def orbit_report(f, starts, cap=3000):
    onsets, periods, norep = [], [], 0
    for s in starts:
        seen, x, n = {}, s, 0
        while n < cap:
            xr = round(x, 9)
            if xr in seen:
                onsets.append(seen[xr]); periods.append(n - seen[xr]); break
            seen[xr] = n
            x = f(x); n += 1
        else:
            norep += 1
    return onsets, periods, norep

for k in (0, 4, 24, 99):
    def f(x, k=k):
        feat = list(BASE); feat[k] = x
        return ensemble(feat)
    on, pe, nr = orbit_report(f, [-2.0, -1.0, 0.0, 0.5, 1.0, 2.0, 2.9])
    print(f"  k={k:2d}: onsets {sorted(set(on))}  periods {sorted(set(pe))}  "
          f"non-repeating {nr}/7")
    if nr:
        print(f"        {nr} start(s) did not repeat within 3000 steps")
print()

print("== L2/L3. cellular automaton on a ring, then thresholded ==")
def ca_run(N, steps):
    s = [((i * 7) % 11) / 11.0 * 2.9 for i in range(N)]
    centre = []
    for _ in range(steps):
        out = []
        for i in range(N):
            feat = list(BASE)
            feat[0] = s[(i - 1) % N]
            feat[1] = s[i]
            feat[2] = s[(i + 1) % N]
            out.append(ensemble(feat))
        s = out
        centre.append(s[N // 2])
    return centre

def first_repeat(seq, dec=9):
    seen = {}
    for n, v in enumerate(seq):
        k = round(v, dec)
        if k in seen:
            return seen[k], n - seen[k]
        seen[k] = n
    return None

for N in (5, 7, 11):
    t0 = time.time()
    c = ca_run(N, 300)
    r = first_repeat(c, 9)
    print(f"  N={N:2d} real: {('onset %d period %d' % r) if r else 'NO repeat in 300'}"
          f"   distinct centre values {len({round(v,9) for v in c})}   ({time.time()-t0:.1f}s)")

print()
print("  thresholded to binary at the median:")
for N in (5, 7, 11):
    c = ca_run(N, 300)
    thr = statistics.median(c)
    b = [1 if v > thr else 0 for v in c]
    r = first_repeat(b, 0)
    print(f"  N={N:2d} binary: {('onset %d period %d' % r) if r else 'NO repeat in 300'}"
          f"   density {sum(b)/len(b):.3f}")
print()

print("== L4. Rule-30-style statistics on the binary centre column ==")
c = ca_run(11, 2000)
thr = statistics.median(c)
b = [1 if v > thr else 0 for v in c]
print(f"  length {len(b)}  density {sum(b)/len(b):.4f}  "
      f"distinct real values {len({round(v,9) for v in c})}")
runs, cur, prev = [], 1, b[0]
for x in b[1:]:
    if x == prev:
        cur += 1
    else:
        runs.append(cur); cur = 1; prev = x
runs.append(cur)
print(f"  bit runs: {len(runs)}  max {max(runs)}  mean {sum(runs)/len(runs):.2f}")
occ = [K for K in range(len(b) - 2) if b[K:K+3] == [0, 1, 0]]
g = [y - x for x, y in zip(occ, occ[1:])]
if g:
    print(f"  010 occurrences {len(occ)}  mean return gap {sum(g)/len(g):.3f}  max {max(g)}")
    print(f"     (Rule 30 fair-coin reference: mean 8, gap 1 never occurs)")
else:
    print(f"  010 occurrences {len(occ)}  -- none, so no return gaps")
print()
print(f"== total {time.time()-t0:.1f}s ==")