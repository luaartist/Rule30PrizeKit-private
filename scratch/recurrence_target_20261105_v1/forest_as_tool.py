#!/usr/bin/env python3
"""
forest_as_tool.py -- treat grok_400_trees.py as a black-box piecewise-constant function.

No provenance labels. A 400-tree ensemble IS a finite partition of feature space; each tree maps a region
to a constant. The only questions that mean anything are structural:

  R1  is the induced map injective on the rows we feed?   (a partition that merges rows cannot separate them)
  R2  how many distinct leaves are reached?               (coarseness on this input distribution)
  R3  is the output sequence eventually periodic?          (a finite partition can still produce aperiodic orbits)
  R4  what is the output alphabet structure?               (values, spread, repeats)

Rule 30: c(t+1,x) = c(t,x-1) XOR (c(t,x) OR c(t,x+1)), zeros outside.
Features: E1 window, 100 cells of row t at offsets -49..+50 (same as feed_rule30_to_forest.py).
"""

import importlib.util, statistics, time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent / "throw_the_forest_20261105_v1" / "grok_400_trees.py"

spec = importlib.util.spec_from_file_location("grok_400_trees", str(MODEL))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

NAMES = [f"randomforest_tree{i}" for i in range(200)] + [f"extratrees_tree{i}" for i in range(200)]
TREES = [getattr(mod, n) for n in NAMES]
print(f"loaded {len(TREES)} trees")

# ---- Rule 30 ---------------------------------------------------------------
T, W = 300, 160          # rows, half-width
rows = []
cur = [0] * (2 * W + 1)
cur[W] = 1
for _ in range(T + 1):
    rows.append(list(cur))
    nxt = [0] * (2 * W + 1)
    for x in range(2 * W + 1):
        l = cur[x - 1] if x > 0 else 0
        c = cur[x]
        r = cur[x + 1] if x + 1 < 2 * W + 1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt

def features(row):
    """100 cells at offsets -49..+50 relative to centre W."""
    return [float(row[W - 49 + k]) for k in range(100)]

# ---- R4/R2: run the ensemble ----------------------------------------------
t0 = time.time()
vecs = []
for t in range(T + 1):
    f = features(rows[t])
    vecs.append(tuple(tr(f) for tr in TREES))
print(f"{T+1} rows x {len(TREES)} trees evaluated in {time.time()-t0:.1f}s")

allvals = [v for vec in vecs for v in vec]
print(f"R4 output values: distinct={len(set(allvals))}  min={min(allvals):.6f}  max={max(allvals):.6f}")
means = [sum(vec) / len(vec) for vec in vecs]
print(f"R4 ensemble mean: distinct={len(set(round(m,6) for m in means))}  "
      f"min={min(means):.6f}  max={max(means):.6f}")

# ---- R1: injectivity -------------------------------------------------------
print(f"R1 distinct output VECTORS: {len(set(vecs))} of {len(vecs)} rows  "
      f"=> {'INJECTIVE on these rows' if len(set(vecs)) == len(vecs) else 'MERGES rows'}")

# per-tree injectivity
inj = sum(1 for j in range(len(TREES)) if len(set(vec[j] for vec in vecs)) == len(vecs))
print(f"R1 trees individually injective on rows: {inj}/{len(TREES)}")

# ---- R2: leaf coarseness ---------------------------------------------------
per_tree_distinct = [len(set(vec[j] for vec in vecs)) for j in range(len(TREES))]
print(f"R2 distinct leaves per tree: mean={statistics.mean(per_tree_distinct):.1f}  "
      f"min={min(per_tree_distinct)}  max={max(per_tree_distinct)}")

# ---- R3: eventual periodicity of the mean sequence -------------------------
def period(seq, cap=60):
    n = len(seq)
    for p in range(1, cap + 1):
        if all(seq[t] == seq[t + p] for t in range(n - p)):
            return p
    return None
print(f"R3 mean sequence eventual period (cap 60): {period(means)}")
print(f"R3 first repeated mean value: ", end="")
seen = {}
rep = None
for i, m in enumerate(means):
    k = round(m, 6)
    if k in seen:
        rep = (seen[k], i, i - seen[k]); break
    seen[k] = i
print(rep if rep else "none within range")