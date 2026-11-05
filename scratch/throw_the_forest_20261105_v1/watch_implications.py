#!/usr/bin/env python3
"""
watch_implications.py -- the follow-up: what do the first implications actually say?

From feed_rule30_to_forest.py:
  * 300/300 distinct outputs, no repeat, when genuine Rule 30 rows are fed in
  * but corr(output, row density) = -0.41 while corr(output, centre) = 0
  * and the same forest froze at period 1 with 3 distinct values when only 1-3
    features were varied

Three questions that follow directly:

  S1  HOW MANY trees respond between consecutive rows? If most of the 400 are static,
      the readout is carried by a few -- and we can name them.
  S2  Does the -0.41 density correlation hold, or decay, over a longer horizon?
  S3  Is ANY single tree's output eventually periodic on the Rule 30 stream? A tree is
      a piecewise-constant function with <= ~1000 leaves, so its image is finite and
      pigeonhole applies to that one tree even though the ensemble as a whole is a sum.
      This is the sharpest thing the forest can tell us: where each individual tree's
      orbit settles, and how long it takes.
"""

import importlib.util, statistics, sys, time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = None
for p in (HERE / "grok_400_trees.py", Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py")):
    if p.is_file():
        MODEL = p; break
spec = importlib.util.spec_from_file_location("grok_400_trees", str(MODEL))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
TREES = [getattr(mod, n) for n in NAMES]

def rule30_rows(D):
    C = D; W = 2 * C + 1
    cur = [0] * W; cur[C] = 1
    rows = [cur]
    for _ in range(D):
        nxt = [0] * W
        for i in range(W):
            l = cur[i-1] if i else 0
            c = cur[i]
            r = cur[i+1] if i+1 < W else 0
            nxt[i] = l ^ (c | r)
        cur = nxt; rows.append(cur)
    return rows, C

STEPS = 1200
rows, C = rule30_rows(STEPS)
def cell(t, c):
    if t < 0 or t >= len(rows): return 0
    i = C + c
    return rows[t][i] if 0 <= i < len(rows[0]) else 0

def feat_row(t):
    return [cell(t, -49 + k) - 0.5 for k in range(100)]

print(f"rule30 rows {len(rows)}, horizon {STEPS}", flush=True)

# all 400 leaf values per step
leaf = [[tr(feat_row(t)) for tr in TREES] for t in range(STEPS)]
print("leaf matrix built", flush=True)

# ---------------------------------------------------------------- S1 sensitivity
print()
print("== S1. how many of the 400 trees change between consecutive rows? ==")
chg = [sum(1 for j in range(400) if leaf[t][j] != leaf[t+1][j]) for t in range(STEPS - 1)]
print(f"  mean {statistics.mean(chg):.1f} of 400 change per step "
      f"({100*statistics.mean(chg)/400:.1f} %),  min {min(chg)}  max {max(chg)}")
static = [j for j in range(400) if len({leaf[t][j] for t in range(STEPS)}) == 1]
print(f"  trees that NEVER change over {STEPS} rows: {len(static)}")
if static[:12]:
    print(f"    first few: {static[:12]}")
nvals = Counter(len({leaf[t][j] for t in range(STEPS)}) for j in range(400))
print("  distinct-leaf-count histogram (trees with k distinct values):")
for k in sorted(nvals)[:12]:
    print(f"    {k:4d} distinct -> {nvals[k]:3d} trees")

# ---------------------------------------------------------------- S3 per-tree orbit
print()
print("== S3. per-tree EVENTUAL period on the Rule 30 stream ==")
print("  detector: smallest p with v[t+p] == v[t] for ALL t >= onset")
print("  (a first-repeat detector would report 'period 1' whenever v[0]==v[1],")
print("   which is 50% of the time by chance -- that is NOT eventual periodicity)")

def eventual_period(v):
    n = len(v)
    for p in range(1, n // 2 + 1):
        # largest t where comparison is possible is n-1-p; find the last mismatch
        last_bad = -1
        for t in range(0, n - p):
            if v[t] != v[t + p]:
                last_bad = t
        if last_bad == -1:
            return 0, p                     # constant from the start
        # period p holds for t > last_bad, i.e. onset = last_bad + 1
        if last_bad + 1 + 2 * p <= n:       # require at least two full periods verified
            return last_bad + 1, p
    return None, None

onsets, periods, none_found = [], [], 0
for j in range(400):
    v = [leaf[t][j] for t in range(STEPS)]
    on, pe = eventual_period(v)
    if on is None:
        none_found += 1
    else:
        onsets.append(on); periods.append(pe)
print(f"  trees with a verified eventual period within {STEPS} rows: {len(periods)}/400")
print(f"  trees with NO verified period: {none_found}")
if periods:
    print(f"  onset   min {min(onsets)}  median {statistics.median(onsets)}  max {max(onsets)}")
    print(f"  period  min {min(periods)}  median {statistics.median(periods)}  max {max(periods)}")
    print(f"  period histogram (top 10): {Counter(periods).most_common(10)}")
    print(f"  how many have period 1 (truly constant tail): {sum(1 for p in periods if p == 1)}")

# ---------------------------------------------------------------- S2 correlation
print()
print("== S2. does the density correlation hold over the longer horizon? ==")
ens = [sum(leaf[t]) / 400 for t in range(STEPS)]
dens = [sum(cell(t, -49 + k) for k in range(100)) / 100.0 for t in range(STEPS)]
ctr = [cell(t, 0) for t in range(STEPS)]
def corr(a, b):
    ma, mb = sum(a)/len(a), sum(b)/len(b)
    num = sum((x-ma)*(y-mb) for x, y in zip(a, b))
    da = sum((x-ma)**2 for x in a) ** 0.5
    db = sum((y-mb)**2 for y in b) ** 0.5
    return num/(da*db) if da*db else float("nan")
W = 200
print("  window-by-window corr(ensemble, row density):")
for s in range(0, STEPS - W + 1, W):
    seg = slice(s, s + W)
    print(f"    t {s:4d}..{s+W-1:4d}: "
          f"dens {corr(dens[seg], ens[seg]):+.4f}   centre {corr(ctr[seg], ens[seg]):+.4f}")
print(f"  overall: density {corr(dens, ens):+.4f}   centre {corr(ctr, ens):+.4f}")
print(f"  ensemble output range [{min(ens):.6f}, {max(ens):.6f}]  "
      f"distinct {len(set(round(v,12) for v in ens))}/{STEPS}")