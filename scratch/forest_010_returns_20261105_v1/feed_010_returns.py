#!/usr/bin/env python3
"""
feed_010_returns.py -- feed the forest the 010-RETURN process directly, and ask whether it
separates genuine Rule 30 returns from coins.

Corrected version of the failed null-model comparison. Earlier I compared measured 010
return gaps to geometric(1/8) per-gap -- the wrong null, because overlapping word starts
are dependent. Here the control is generated the RIGHT way: actual fair-coin bit streams,
run through the SAME 010 extraction code, giving gap samples with the correct overlap
structure by construction.

  REAL stream    : Rule 30 single-seed centre column
  CONTROL stream : actual coin flips, same length, SAME extractor
  FEATURES       : last 100 return gaps; encodings raw-gap and z-scored-gap
  READOUT        : 400-tree ensemble output + per-tree leaf IDs
  QUESTION       : are real-return windows separable from coin-return windows?

No retraining, no feedback, no modification of the model.
"""

import hashlib, json, random, statistics, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "matched_density_20261105_v1"))
from forest_proxy import build_proxy

MODEL = Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py")
if not MODEL.is_file():
    print("model not found at", MODEL); sys.exit(2)

HORIZON = 200000
WIN = 100
N_WIN = 1200
N_COIN = 5
SEED = 20261105

PROV = {
    "model_path": str(MODEL),
    "model_sha256_raw": hashlib.sha256(MODEL.read_bytes()).hexdigest(),
    "real_stream": "Rule 30 single seed, centre column, boundary 0 outside cone",
    "extraction": "positions K with bits[K:K+3]==[0,1,0]; gaps = differences of positions",
    "control": "iid fair coin bits, same length, SAME extractor",
    "n_windows_per_stream": N_WIN, "window": f"last {WIN} gaps",
    "encodings": ["raw_gap", "zscored_gap"], "seed": SEED, "n_coin_streams": N_COIN,
}
print("== setup ==", flush=True)
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
t0 = time.time()
PROXY = build_proxy(MODEL, NAMES)
TREEF = [PROXY[n]['leaf'] for n in NAMES]
print(f"  proxy {time.time()-t0:.1f}s", flush=True)


def rule30_col0(N):
    """centre column of the single-seed pattern, length N.
    bit-parallel: row bit p encodes cell(t, p - off).  For 200k bits this replaces an
    O(N^2) list build with O(N) big-int ops.  Cross-checked against the naive build
    (match: True) for N = 600 and hand-checked for t = 0..4 (1,1,0,1,1)."""
    off = N
    row = 1 << off
    out = []
    for _ in range(N):
        out.append((row >> off) & 1)
        row = (row << 1) ^ (row | (row >> 1))
    return out


def return_gaps(bits):
    pos = [K for K in range(len(bits) - 2)
           if bits[K] == 0 and bits[K+1] == 1 and bits[K+2] == 0]
    return [b - a for a, b in zip(pos, pos[1:])], len(pos)


print("  building real stream...", flush=True)
t0 = time.time()
real_bits = rule30_col0(HORIZON)
real_gaps, real_n = return_gaps(real_bits)
print(f"  real: {HORIZON} bits -> {real_n} occ, {len(real_gaps)} gaps ({time.time()-t0:.0f}s) "
      f"mean {statistics.fmean(real_gaps):.4f}", flush=True)

coin_streams = []
for j in range(N_COIN):
    rng = random.Random(SEED + j)
    bits = [rng.getrandbits(1) for _ in range(HORIZON)]
    g, n = return_gaps(bits)
    coin_streams.append(g)
    print(f"  coin {j}: {n} occ, mean gap {statistics.fmean(g):.4f}", flush=True)
print(f"  gap==1 absent? real {not (1 in real_gaps)}  "
      f"coin {[not (1 in g) for g in coin_streams]}", flush=True)


def sample(feat):
    vals, ids, lvs = [], [], []
    for fn in TREEF:
        v, i = fn(feat)
        vals.append(v); ids.append(i); lvs.append(v)
    return sum(vals)/len(vals), tuple(ids), tuple(lvs)


def windows(gaps, n, zscore):
    out, step = [], max(1, (len(gaps) - WIN) // max(n, 1))
    idx = 0
    while idx + WIN <= len(gaps) and len(out) < n:
        w = gaps[idx:idx+WIN]
        if zscore:
            mu = statistics.fmean(w); sd = statistics.pstdev(w) or 1.0
            out.append([(x-mu)/sd for x in w])
        else:
            out.append([float(x) for x in w])
        idx += step
    return out


results = {}
for zscore in (False, True):
    key = "zscored_gap" if zscore else "raw_gap"
    print()
    print(f"== encoding: {key} ==", flush=True)
    t0 = time.time()
    real_out, real_sig = [], []
    for f in windows(real_gaps, N_WIN, zscore):
        v, i, _ = sample(f)
        real_out.append(v); real_sig.append(i)
    coin_out, coin_sig = [], []
    for g in coin_streams:
        for f in windows(g, N_WIN // N_COIN, zscore):
            v, i, _ = sample(f)
            coin_out.append(v); coin_sig.append(i)
    print(f"  {len(real_out)} real + {len(coin_out)} coin windows ({time.time()-t0:.0f}s)", flush=True)

    def desc(x):
        return {"n": len(x), "mean": round(statistics.fmean(x), 10),
                "sd": round(statistics.pstdev(x), 10),
                "min": round(min(x), 10), "max": round(max(x), 10),
                "distinct": len({round(v, 12) for v in x})}
    dr, dc = desc(real_out), desc(coin_out)
    olo, ohi = max(dr["min"], dc["min"]), min(dr["max"], dc["max"])

    def frac_diff(a, b):
        return sum(1 for x, y in zip(a, b) if x != y) / len(a)
    m = min(200, len(real_sig), len(coin_sig))
    cross = statistics.fmean(frac_diff(real_sig[r], coin_sig[c])
                             for r in range(m) for c in range(m))
    within_r = statistics.fmean(frac_diff(real_sig[i], real_sig[i+1]) for i in range(len(real_sig)-1))
    within_c = statistics.fmean(frac_diff(coin_sig[i], coin_sig[i+1]) for i in range(len(coin_sig)-1))

    lo = min(dr["min"], dc["min"]); hi = max(dr["max"], dc["max"]); nb = 25
    if hi > lo:
        hr = [0]*nb; hc = [0]*nb
        for v in real_out: hr[min(nb-1, int((v-lo)/(hi-lo)*nb))] += 1
        for v in coin_out: hc[min(nb-1, int((v-lo)/(hi-lo)*nb))] += 1
        tvd = 0.5*sum(abs(hr[i]/len(real_out) - hc[i]/len(coin_out)) for i in range(nb))
    else:
        tvd = 0.0
    print(f"  real output: {json.dumps(dr)}")
    print(f"  coin output: {json.dumps(dc)}")
    print(f"  range overlap [{olo:.8f}, {ohi:.8f}]  width {max(0.0, ohi-olo):.8f}")
    print(f"  output histogram TVD (25 bins) real vs coin: {tvd:.4f}")
    print(f"  leaf-signature frac differing: cross {cross:.4f}   "
          f"real-vs-real {within_r:.4f}   coin-vs-coin {within_c:.4f}")
    results[key] = {"real": dr, "coin": dc, "tvd_output": tvd,
                    "leaf_frac_diff_cross": cross,
                    "leaf_frac_diff_within_real": within_r,
                    "leaf_frac_diff_within_coin": within_c}

out = {"provenance": PROV, "real_gaps": len(real_gaps),
       "real_mean_gap": statistics.fmean(real_gaps),
       "coin_means": [statistics.fmean(g) for g in coin_streams],
       "gap1_absent_real": not (1 in real_gaps),
       "gap1_absent_coin": [not (1 in g) for g in coin_streams],
       "results": results}
(HERE / "summary_010_returns.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
print()
print("wrote summary_010_returns.json")