#!/usr/bin/env python3
"""
feed_rule30_to_forest.py -- push genuine Rule 30 through the 400-tree ensemble and
watch what comes out, step by step, reporting first implications as they appear.

Not a mimicry test. The forest is a fixed learned function R^100 -> R. We feed it
real Rule 30 data and record the response trajectory. What we are looking for:

  W1  the FIRST outputs, so we can see the immediate implications rather than a summary
  W2  how many distinct values the forest produces on the Rule 30 stream
      (if this saturates, the forest is a low-resolution readout)
  W3  whether that readout is eventually periodic, and with what period
  W4  how many of the 400 trees actually respond -- sensitivity, which trees move
  W5  whether the readout tracks anything recognisable (centre value, density)

Three input encodings, because the trees split at thresholds near 0 (standardised
feature space), so raw {0,1} bits and {-1,+1} bits are different experiments:

  E1  row window:    features[k] = cell(t, -49 + k)          (100 cells of row t)
  E2  centre history: features[k] = cell(t - 99 + k, 0)      (last 100 centre values)
  E3  sub-diagonal:   features[k] = cell(k, 0)               (fixed, watch it change as t grows
                                                              only through later coordinates)
"""

import importlib.util, statistics, sys, time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = None
for p in (HERE / "grok_400_trees.py",
          HERE / "models" / "grok_400_trees.py",
          Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py")):
    if p.is_file():
        MODEL = p
        break
if MODEL is None:
    print("model not found"); sys.exit(2)

t0 = time.time()
spec = importlib.util.spec_from_file_location("grok_400_trees", str(MODEL))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
TREES = [getattr(mod, n) for n in NAMES]
print(f"model {MODEL.name}  {len(TREES)} trees  imported {time.time()-t0:.1f}s", flush=True)

def ensemble(feat):
    return sum(t(feat) for t in TREES) / len(TREES)

# ---------------------------------------------------------------- Rule 30
def rule30_rows(D):
    """cell t c for c in [-D, D], single seed at 0. returns list of dicts."""
    C = D
    W = 2 * C + 1
    rows = []
    cur = [0] * W
    cur[C] = 1
    rows.append(cur)
    for _ in range(D):
        nxt = [0] * W
        for i in range(W):
            l = cur[i - 1] if i > 0 else 0
            c = cur[i]
            r = cur[i + 1] if i + 1 < W else 0
            nxt[i] = l ^ (c | r)
        cur = nxt
        rows.append(cur)
    return rows, C

D = 400          # build 400 rows, wide enough that the cone never clips
rows, C = rule30_rows(D)
print(f"rule30: {len(rows)} rows, half-width {C}", flush=True)

def cell(t, c):
    if t < 0 or t >= len(rows):
        return 0
    i = C + c
    if i < 0 or i >= len(rows[0]):
        return 0
    return rows[t][i]

# ---------------------------------------------------------------- encoders
def enc_row(t, scale):
    return [scale * cell(t, -49 + k) for k in range(100)]

def enc_history(t, scale):
    return [scale * cell(t - 99 + k, 0) if t - 99 + k >= 0 else 0.0 for k in range(100)]

def enc_diag(t, scale):
    # sub-diagonal: depth k, time t-k ; so at fixed t it walks the diagonal
    return [scale * cell(t - k, -k) if t - k >= 0 else 0.0 for k in range(100)]

ENCODERS = [("E1 row window    ", enc_row),
            ("E2 centre history", enc_history),
            ("E3 sub-diagonal   ", enc_diag)]

STEPS = 300

for label, enc in ENCODERS:
    for scale, sname in ((1.0, "raw {0,1}"), (2.0, "as {-1,+1}")):
        vals = []
        for t in range(STEPS):
            feat = [v - (0.5 * scale) for v in enc(t, scale)]   # centre the bits
            vals.append(round(ensemble(feat), 12))
        print()
        print(f"== {label}  {sname} ==")
        print("  W1 first 24 outputs:")
        for i in range(0, 24, 6):
            print("     t=%3d..%3d  " % (i, i + 5) +
                  "  ".join(f"{v:+.6f}" for v in vals[i:i + 6]))
        uniq = len(set(vals))
        print(f"  W2 distinct outputs over {STEPS} steps: {uniq}")
        # W3 first repeat
        seen, rep = {}, None
        for n, v in enumerate(vals):
            if v in seen:
                rep = (seen[v], n - seen[v]); break
            seen[v] = n
        print(f"  W3 first repeat: {('onset %d period %d' % rep) if rep else 'none in 300 steps'}")
        d = [b - a for a, b in zip(vals, vals[1:])]
        print(f"     step-to-step change: max |dv| {max(abs(x) for x in d):.8f}  "
              f"mean |dv| {sum(abs(x) for x in d)/len(d):.8f}")
        # W5 correlation with centre value and with row density
        cvals = [cell(t, 0) for t in range(STEPS)]
        dens = [sum(cell(t, -49 + k) for k in range(100)) / 100.0 for t in range(STEPS)]
        def corr(a, b):
            ma, mb = sum(a)/len(a), sum(b)/len(b)
            num = sum((x-ma)*(y-mb) for x, y in zip(a, b))
            da = sum((x-ma)**2 for x in a) ** 0.5
            db = sum((y-mb)**2 for y in b) ** 0.5
            return num/(da*db) if da*db else float("nan")
        print(f"  W5 corr(output, centre) {corr(vals, cvals):+.4f}   "
              f"corr(output, row density) {corr(vals, dens):+.4f}")

print()
print(f"== total {time.time()-t0:.1f}s ==")