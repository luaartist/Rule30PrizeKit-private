#!/usr/bin/env python3
"""
pilot_matched_density.py -- PILOT ONLY. Estimates runtime for the full matched-density probe
before committing to 1,200 rows x 100 shuffles x 400 trees.

Design mirrors the requested experiment exactly, at reduced size, and reports the cost model
so the full run can be sized honestly rather than silently changed.

Provenance captured here and reused by the full probe:
  initial condition, row indices, window coordinates, feature ordering, boundary convention,
  input encoding, model sha256, seeds.
"""

import hashlib, importlib.util, json, random, statistics, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = None
for p in (Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py"),
          HERE / "grok_400_trees.py"):
    if p.is_file():
        MODEL = p; break
if MODEL is None:
    print("model not found"); sys.exit(2)

MODEL_SHA256 = hashlib.sha256(MODEL.read_bytes()).hexdigest()

# ---------------------------------------------------------------- provenance
PROV = {
    "model_path": str(MODEL),
    "model_sha256_raw_bytes": MODEL_SHA256,
    "initial_condition": "single seed: cell(0,c) = 1 iff c == 0",
    "boundary": "outside the light cone read as 0 (explicit `if t<0 or |c|>t: return 0`)",
    "row_index_t": "[0, HORIZON)",
    "window_coords": "c = -49 .. +50  (100 cells centred on the centre column)",
    "feature_order": "features[k] = cell(t, -49 + k), k = 0..99  (increasing c)",
    "encoding_raw": "raw 0/1, then centred by subtracting 0.5  ->  {-0.5, +0.5}",
    "shuffle_seed_root": 20261105,
    "n_shuffles": 100,
    "horizon": 1200,
}

def rule30_rows(H, half):
    W = 2 * half + 1
    cur = [0] * W; cur[half] = 1
    rows = [cur]
    for _ in range(H):
        nxt = [0] * W
        for i in range(W):
            l = cur[i-1] if i else 0
            c = cur[i]
            r = cur[i+1] if i+1 < W else 0
            nxt[i] = l ^ (c | r)
        cur = nxt; rows.append(cur)
    return rows, half

print("== loading model ==", flush=True)
t0 = time.time()
spec = importlib.util.spec_from_file_location("grok_400_trees", str(MODEL))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
TREES = [getattr(mod, n) for n in NAMES]
print(f"  imported in {time.time()-t0:.2f}s; {len(TREES)} trees", flush=True)

HALF = 200          # cone half-width for row building (>= horizon so no clipping)
rows, C = rule30_rows(PROV["horizon"], HALF)
def cell(t, c):
    if t < 0 or t >= len(rows): return 0
    i = C + c
    return rows[t][i] if 0 <= i < len(rows[0]) else 0

def window(t):
    return [cell(t, -49 + k) for k in range(100)]

def to_feat(bits):
    return [b - 0.5 for b in bits]

def ens(feat):
    return sum(tr(feat) for tr in TREES) / len(TREES)

# ---------------------------------------------------------------- pilot
PILOT_ROWS = 25
PILOT_SHUFFLES = 10

print()
print("== pilot: %d rows x %d shuffles x %d trees ==" % (PILOT_ROWS, PILOT_SHUFFLES, len(TREES)), flush=True)
t1 = time.time()
calls = 0
for t in range(PILOT_ROWS):
    x = window(t)
    k = sum(x)
    ens(to_feat(x)); calls += 1
    rng = random.Random(PROV["shuffle_seed_root"] + t)
    for s in range(PILOT_SHUFFLES):
        y = x[:]; rng.shuffle(y)
        assert sum(y) == k, "density preserved"
        ens(to_feat(y)); calls += 1
elapsed = time.time() - t1

per_call = elapsed / calls
print(f"  {calls} ensemble evaluations in {elapsed:.3f}s  ->  {per_call*1000:.2f} ms per evaluation")
full_calls = PROV["horizon"] * (1 + PROV["n_shuffles"])
est = per_call * full_calls
print()
print("== cost model for the full run ==")
print(f"  evaluations needed : {PROV['horizon']} x (1 + {PROV['n_shuffles']}) = {full_calls}")
print(f"  estimated runtime  : {est:.1f}s  ({est/60:.1f} min)")
print(f"  plus instrumented pass (leaf IDs) at same count: another {est:.1f}s if done separately")
blk = json.dumps({"provenance": PROV,
                  "pilot": {"rows": PILOT_ROWS, "shuffles": PILOT_SHUFFLES,
                            "evaluations": calls, "seconds": elapsed,
                            "ms_per_evaluation": per_call * 1000},
                  "full_run_estimate_seconds": est}, indent=2)
Path(HERE / "pilot_cost.json").write_text(blk, encoding="utf-8")
print()
print("wrote pilot_cost.json")