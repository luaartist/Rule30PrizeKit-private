#!/usr/bin/env python3
"""
throw_the_forest.py -- throw the 400-tree ensemble at three different problems and
record whatever comes out, including nothing.

The forest is a deterministic function  ensemble: R^100 -> R  built from 400
piecewise-constant decision trees. It is COMPLETELY decidable: finite leaves
(407,928), finite distinct values (33,570). That is the opposite of Rule 30, which
is exactly why it is worth looking at: it is the case where the same questions
have answers, and the shape of the answers may be instructive.

Experiment A -- ITERATE THE ENSEMBLE AS A 1D MAP.
    Fix 99 features, let feature[k] vary. Then  f(x) = ensemble(feat with [k]=x)
    is a piecewise-constant map R -> R with FINITELY many values. Iterating
    x_{n+1} = f(x_n) therefore enters a finite image, so every orbit is eventually
    periodic BY PIGEONHOLE -- and we can measure the actual periods.
    Contrast: Rule 30's centre column is the same question with no finite image.

Experiment B -- BUILD A CELLULAR AUTOMATON OUT OF IT.
    Ring of N sites, each a real number. At each step site i sees
    [s_{i-1}, s_i, s_{i+1}] (features 0..2, rest pinned). Evaluate the forest, that
    is the new value. Now it IS a CA, with a learned local rule instead of Rule 30.
    Ask the Rule 30 question: is the centre column eventually periodic? Measure.

Experiment C -- STRUCTURAL STATISTICS of the trees themselves.
    Which features do they split on, how deep, what leaf value distribution.
"""

import importlib.util, math, statistics, sys, time
from collections import Counter

MODEL = "models/grok_400_trees.py"
t0 = time.time()

spec = importlib.util.spec_from_file_location("grok_400_trees", MODEL)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
print(f"== loaded {MODEL} in {time.time()-t0:.1f}s ==", flush=True)

NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
TREES = [getattr(mod, n) for n in NAMES]
print(f"  {len(TREES)} trees resolved", flush=True)

def ensemble(feat):
    return sum(t(feat) for t in TREES) / len(TREES)

# ---------------------------------------------------------------- C: structure
print()
print("== C. structural statistics ==")
# feature usage, by parsing the source once
feat_count = Counter()
maxdepth_seen = 0
with open(MODEL, "rb") as f:
    for line in f:
        s = line.lstrip()
        if s.startswith(b"if features["):
            j = s.index(b"[") + 1
            k = s.index(b"]", j)
            try:
                feat_count[int(s[j:k])] += 1
            except ValueError:
                pass
print(f"  split conditions: {sum(feat_count.values())}")
print(f"  distinct features split on: {len(feat_count)} of 100")
top = feat_count.most_common(12)
print("  most-used features (index x splits):")
for k, c in top:
    print(f"    features[{k:2d}] : {c:7d}")

# ---------------------------------------------------------------- A: iterate
print()
print("== A. iterate the ensemble as a 1D map ==")
print("   f(x) = ensemble with feature[k] = x, other 99 pinned at 0.5")
base = [0.5] * 100

def make_f(k):
    def f(x):
        feat = list(base)
        feat[k] = x
        return ensemble(feat)
    return f

for k in (0, 4, 24, 46, 99):
    f = make_f(k)
    # measure the image on a grid
    img = sorted({round(f(i / 200.0), 12) for i in range(-400, 401)})
    # iterate from several starts
    periods, onsets, norep = [], [], 0
    for start in (-2.0, -1.0, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 2.9):
        seen, x, n = {}, start, 0
        while n < 5000:
            xr = round(x, 10)
            if xr in seen:
                periods.append(n - seen[xr]); onsets.append(seen[xr]); break
            seen[xr] = n
            x = f(x); n += 1
        else:
            norep += 1
    print(f"  k={k:2d}: |image| on grid = {len(img):4d}  "
          f"range [{img[0]:.4f}, {img[-1]:.4f}]")
    if periods:
        print(f"         orbits: onsets {sorted(set(onsets))}  "
              f"periods {sorted(set(periods))}  non-repeating {norep}/9")

# ---------------------------------------------------------------- B: CA
print()
print("== B. turn it into a cellular automaton ==")
print("   ring of N sites, site i sees [s_{i-1}, s_i, s_{i+1}] in features[0..2]")

def ca_step(s, N):
    out = []
    for i in range(N):
        feat = list(base)
        feat[0] = s[(i - 1) % N]
        feat[1] = s[i]
        feat[2] = s[(i + 1) % N]
        out.append(ensemble(feat))
    return out

def classify(seq):
    """return (onset, period) or None"""
    seen = {}
    for n, v in enumerate(seq):
        k = round(v, 12)
        if k in seen:
            return seen[k], n - seen[k]
        seen[k] = n
    return None

for N in (5, 7, 11):
    # start from a mixed configuration
    s = [((i * 7) % 11) / 11.0 * 2.9 for i in range(N)]
    hist = []
    for _ in range(400):
        s = ca_step(s, N)
        hist.append(s[N // 2])
    c = classify(hist)
    if c:
        print(f"  N={N:2d}: centre column repeats: onset {c[0]}, period {c[1]}")
    else:
        print(f"  N={N:2d}: centre column did NOT repeat in 400 steps")
    print(f"         distinct centre values seen: {len({round(v,10) for v in hist})}")

print()
print(f"== done in {time.time()-t0:.1f}s ==")