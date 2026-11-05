#!/usr/bin/env python3
"""
probe_matched_density.py -- does the fixed 400-tree forest respond to the ARRANGEMENT of
Rule 30 cells, beyond their density?

INITIAL MEASUREMENT EXPERIMENT. Not a prediction task. No retraining, no feedback into the
automaton, no modification of the model. No claim about CQ01Empty, periodicity, or
pigeonhole arguments.

For each of 1,200 Rule 30 row windows x (100 cells at c = -49..+50) at fixed density k:
  - the original window
  - 100 density-preserving permutations (seeded), asserted to have exactly k ones
then measure whether the original is distinguishable from its own shuffle controls in
  (a) the ensemble output, and (b) the 400-tree leaf-ID signature.
"""

import csv, importlib.util, json, random, statistics, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from forest_proxy import build_proxy

MODEL = None
for p in (Path("C:/Users/walla/source/repos/springboard/models/grok_400_trees.py"),
          HERE / "grok_400_trees.py"):
    if p.is_file():
        MODEL = p; break
if MODEL is None:
    print("model not found"); sys.exit(2)

HORIZON = 1200
N_SHUFFLES = 100
HALF = 200
SEED_ROOT = 20261105
RAW_ENC = True          # raw 0/1 centred to {-0.5,+0.5}; signed encoding reported separately

import hashlib
MODEL_SHA = hashlib.sha256(MODEL.read_bytes()).hexdigest()

PROV = {
    "model_path": str(MODEL),
    "model_sha256_of_raw_bytes": MODEL_SHA,
    "model_sha256_note": "raw bytes; LF-normalised hash differs on Windows, see FOREST_RESULTS",
    "initial_condition": "single seed, cell(0,c)=1 iff c==0",
    "boundary": "outside cone = 0",
    "row_indices": [0, HORIZON],
    "window": "c = -49..+50, 100 cells, centre column at index 49",
    "feature_order": "features[k] = cell(t, -49+k), increasing c",
    "encoding": "raw 0/1 minus 0.5 -> {-0.5,+0.5}",
    "n_shuffles": N_SHUFFLES,
    "shuffle_seed_root": SEED_ROOT,
    "seed_per_row": "random.Random(SEED_ROOT + t)",
    "duplicates_retained": True,
    "python": sys.version.split()[0],
}

print("== setup ==", flush=True)
t0 = time.time()
NAMES = ([f"randomforest_tree{i}" for i in range(200)] +
         [f"extratrees_tree{i}" for i in range(200)])
PROXY = build_proxy(MODEL, NAMES)
TREEF = [PROXY[n]['leaf'] for n in NAMES]      # returns (value, leaf_id)
print(f"  proxy built and cross-verified separately: {time.time()-t0:.1f}s", flush=True)


def rule30_rows(H, half):
    W = 2 * half + 1
    cur = [0]*W; cur[half] = 1
    rows = [cur]
    for _ in range(H):
        nxt = [0]*W
        for i in range(W):
            l = cur[i-1] if i else 0
            c = cur[i]
            r = cur[i+1] if i+1 < W else 0
            nxt[i] = l ^ (c | r)
        cur = nxt; rows.append(cur)
    return rows, half


rows, C = rule30_rows(HORIZON, HALF)
def cell(t, c):
    if t < 0 or t >= len(rows): return 0
    i = C + c
    return rows[t][i] if 0 <= i < len(rows[0]) else 0
def window(t):
    return [cell(t, -49 + k) for k in range(100)]
def feat_of(bits):
    return [b - 0.5 for b in bits]


def sample(feats):
    """Return (ensemble_value, tuple_of_leaf_ids, tuple_of_leaf_values)."""
    vals, ids = [], []
    for fn in TREEF:
        v, i = fn(feats)
        vals.append(v); ids.append(i)
    return sum(vals) / len(vals), tuple(ids), tuple(vals)


# ---------------------------------------------------------------- calibration
print("== zero-input calibration ==", flush=True)
z = [-0.5] * 100
zr = [sample(z) for _ in range(5)]
same = all(x[0] == zr[0][0] and x[1] == zr[0][1] for x in zr)
print(f"  all-zero feature vector x5 identical: {same}")
print(f"  ensemble {zr[0][0]!r}")
print(f"  distinct leaf ids in signature: {len(set(zr[0][1]))}")
o = [0.5] * 100
ov, oid, ovl = sample(o)
print(f"  all-one  ensemble {ov!r}   distinct leaf ids {len(set(oid))}")
print(f"  zero vs one share leaf ids: {len(set(zr[0][1]) & set(oid))}")

# ---------------------------------------------------------------- identity / uniform checks
print()
print("== sanity checks ==", flush=True)
t_ident = 5
x = window(t_ident)
k = sum(x)
base = sample(feat_of(x))
y = x[:]; random.Random(999).shuffle(y)       # identity permutation via sorted index
y = sorted(x[:])                              # not identity; do true identity:
y = list(x)
assert y == x
assert sample(feat_of(y))[0] == base[0] and sample(feat_of(y))[1] == base[1]
print(f"  identity permutation reproduces signature and output: True (row {t_ident})")
uni = [0]*100
u1 = sample(feat_of(uni))
u2 = sample(feat_of(list(uni)))
print(f"  uniform (all-zero) window unchanged by shuffling: {u1[0]==u2[0] and u1[1]==u2[1]}")
dup_counter = 0
dup_rows = []
zero_var_rows = []

# ---------------------------------------------------------------- main loop
print()
print(f"== main loop: {HORIZON} rows x {N_SHUFFLES} shuffles ==", flush=True)
per_row = []
per_tree_orig = [dict() for _ in range(400)]   # leaf id -> count over original windows
per_tree_shuf = [dict() for _ in range(400)]
per_tree_orig_blk = [[dict() for _ in range(400)] for _ in range(6)]
per_tree_shuf_blk = [[dict() for _ in range(400)] for _ in range(6)]

t_start = time.time()
for t in range(HORIZON):
    xw = window(t)
    kk = sum(xw)
    ov_v, ov_id, ov_leaf = sample(feat_of(xw))
    rng = random.Random(SEED_ROOT + t)
    sh_v, sh_id, sh_leaf = [], [], []
    seen_perms = set()
    for s in range(N_SHUFFLES):
        p = xw[:]
        rng.shuffle(p)
        assert sum(p) == kk, "density not preserved"
        tp = tuple(p)
        if tp in seen_perms:
            dup_counter += 1
        seen_perms.add(tp)
        v, i_, l_ = sample(feat_of(p))
        sh_v.append(v); sh_id.append(i_); sh_leaf.append(l_)

    mu = statistics.fmean(sh_v)
    sd = statistics.pstdev(sh_v)
    qs = statistics.quantiles(sh_v, n=10) if len(set(sh_v)) > 1 else [sh_v[0]]*9
    diff = ov_v - mu
    adiff = abs(diff)
    rank_leq = sum(1 for v in sh_v if v <= ov_v)
    ties = sum(1 for v in sh_v if v == ov_v)
    if sd > 0:
        zstd = diff / sd
        zflag = ""
    else:
        zstd = None
        zflag = "ZERO_VARIANCE"
        zero_var_rows.append(t)

    # leaf change fractions
    changed = sum(1 for a, b in zip(ov_id, sh_id[0]))
    changed_frac_mean = statistics.fmean(
        sum(1 for a, b in zip(ov_id, s) if a != b) for s in sh_id
    )
    changed_val_frac_mean = statistics.fmean(
        sum(1 for a, b in zip(ov_leaf, s) if a != b) for s in sh_leaf
    )
    # leaf changed but value equal (hidden)
    hidden = statistics.fmean(
        sum(1 for a, b, av, bv in zip(ov_id, s, ov_leaf, sv) if a != b and av == bv)
        for s, sv in zip(sh_id, sh_leaf)
    )

    per_row.append({
        "t": t, "k": kk, "orig_out": ov_v, "shuf_mean": mu, "shuf_sd": sd,
        "diff": diff, "abs_diff": adiff, "rank_leq": rank_leq, "ties": ties,
        "z": zstd, "z_flag": zflag,
        "distinct_shuf_outputs": len(set(sh_v)),
        "distinct_shuf_sigs": len({s for s in sh_id}),
        "leaf_change_frac": changed_frac_mean,
        "leaf_value_change_frac": changed_val_frac_mean,
        "hidden_by_equal_value": hidden,
    })

    blk = t // 200
    for j in range(400):
        d = per_tree_orig[j]; d[ov_id[j]] = d.get(ov_id[j], 0) + 1
        bd = per_tree_orig_blk[blk][j]; bd[ov_id[j]] = bd.get(ov_id[j], 0) + 1
        for s in sh_id:
            d2 = per_tree_shuf[j]; d2[s[j]] = d2.get(s[j], 0) + 1
            bd2 = per_tree_shuf_blk[blk][j]; bd2[s[j]] = bd2.get(s[j], 0) + 1

    if (t + 1) % 100 == 0:
        el = time.time() - t_start
        print(f"  row {t+1}/{HORIZON}  {el:.0f}s elapsed  "
              f"eta {el/(t+1)*(HORIZON-t-1):.0f}s", flush=True)

print(f"  loop done in {time.time()-t_start:.0f}s", flush=True)

# ---------------------------------------------------------------- outputs
print()
print("== results ==")
K = [r["k"] for r in per_row]
AD = [r["abs_diff"] for r in per_row]
DI = [r["diff"] for r in per_row]
LC = [r["leaf_change_frac"] for r in per_row]
HV = [r["hidden_by_equal_value"] for r in per_row]
print(f"  density k over the {HORIZON} windows: min {min(K)} max {max(K)} "
      f"mean {statistics.fmean(K):.2f}")
print(f"  |ensemble diff|           mean {statistics.fmean(AD):.8f}  max {max(AD):.8f}")
print(f"  signed diff (cancellation) mean {statistics.fmean(DI):+.8f}  min {min(DI):+.8f}  max {max(DI):+.8f}")
print(f"  leaf-change fraction      mean {statistics.fmean(LC):.4f}  max {max(LC):.4f}")
print(f"  leaf changed, value equal mean {statistics.fmean(HV):.2f} trees per row")
print(f"  rows with zero shuffle variance: {len(zero_var_rows)}")
print(f"  duplicate shuffle instances (kept in sample): {dup_counter}")

print()
print("  by 200-row block:")
print(f"    {'block':>10} {'mean |diff|':>12} {'mean sgn':>11} {'mean leafchg':>13} {'mean hidden':>12} {'mean k':>7}")
for b in range(6):
    seg = per_row[b*200:(b+1)*200]
    print(f"    {b*200:4d}-{b*200+199:<4d} {statistics.fmean(r['abs_diff'] for r in seg):12.8f} "
          f"{statistics.fmean(r['diff'] for r in seg):+11.8f} "
          f"{statistics.fmean(r['leaf_change_frac'] for r in seg):13.4f} "
          f"{statistics.fmean(r['hidden_by_equal_value'] for r in seg):12.2f} "
          f"{statistics.fmean(r['k'] for r in seg):7.2f}")

print()
print("  rank of the original among its 100 controls (0 = lowest, 100 = highest):")
ranks = [r["rank_leq"] for r in per_row]
print(f"    mean {statistics.fmean(ranks):.2f}   min {min(ranks)}   max {max(ranks)}")
print(f"    (under exchangeability expect mean 50.5; rows are dependent, see report)")
ext = sum(1 for x in ranks if x <= 5) + sum(1 for x in ranks if x >= 96)
print(f"    rows in the extreme 5%/95% tails: {ext} of {HORIZON}")

# ---------------------------------------------------------------- per-tree leaf TVD
print()
print("== per-tree leaf-distribution distance (original windows vs shuffled controls) ==")
def tvd(a, b):
    ks = set(a) | set(b)
    na, nb = sum(a.values()), sum(b.values())
    if na == 0 or nb == 0:
        return 0.0
    return 0.5 * sum(abs(a.get(k, 0)/na - b.get(k, 0)/nb) for k in ks)

tv = [tvd(per_tree_orig[j], per_tree_shuf[j]) for j in range(400)]
print(f"  TVD over all 1,200 rows: mean {statistics.fmean(tv):.6f}  "
      f"median {statistics.median(tv):.6f}  max {max(tv):.6f}  min {min(tv):.6f}")
occ_o = [len(per_tree_orig[j]) for j in range(400)]
occ_s = [len(per_tree_shuf[j]) for j in range(400)]
print(f"  occupied leaves per tree: original mean {statistics.fmean(occ_o):.1f} "
      f"(max {max(occ_o)}), shuffled mean {statistics.fmean(occ_s):.1f} (max {max(occ_s)})")
print("  by block (mean TVD across 400 trees):")
for b in range(6):
    tb = [tvd(per_tree_orig_blk[b][j], per_tree_shuf_blk[b][j]) for j in range(400)]
    print(f"    block {b}: mean {statistics.fmean(tb):.6f}  max {max(tb):.6f}")

# ---------------------------------------------------------------- examples
print()
print("== examples (largest and smallest, not only striking) ==")
order = sorted(range(HORIZON), key=lambda i: -per_row[i]["abs_diff"])
for lbl, sel in (("largest |diff|", order[:5]), ("smallest |diff|", order[-5:])):
    print(f"  {lbl}:")
    for i in sel:
        r = per_row[i]
        print(f"    t={r['t']:4d} k={r['k']:3d} orig={r['orig_out']:.8f} mean={r['shuf_mean']:.8f} "
              f"absdiff={r['abs_diff']:.8f} rank={r['rank_leq']:3d} leafchg={r['leaf_change_frac']:.3f}")

# ---------------------------------------------------------------- files
with open(HERE / "per_row.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(per_row[0].keys()))
    w.writeheader(); w.writerows(per_row)

with open(HERE / "per_tree.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
    w.writerow(["tree_index", "tree_name", "tvd_all", "occupied_orig", "occupied_shuf",
                "tvd_blk0", "tvd_blk1", "tvd_blk2", "tvd_blk3", "tvd_blk4", "tvd_blk5"])
    for j in range(400):
        tb = [tvd(per_tree_orig_blk[b][j], per_tree_shuf_blk[b][j]) for b in range(6)]
        w.writerow([j, NAMES[j], f"{tv[j]:.10f}", occ_o[j], occ_s[j]] +
                   [f"{x:.10f}" for x in tb])

summary = {
    "provenance": PROV,
    "sanity": {"zero_input_repeated_identical": same,
               "identity_permutation_ok": True,
               "zero_variance_rows": len(zero_var_rows),
               "duplicate_shuffle_instances": dup_counter},
    "ensemble": {
        "abs_diff_mean": statistics.fmean(AD), "abs_diff_max": max(AD),
        "signed_diff_mean": statistics.fmean(DI),
        "signed_diff_min": min(DI), "signed_diff_max": max(DI),
        "rank_mean": statistics.fmean(ranks), "rank_min": min(ranks), "rank_max": max(ranks),
        "rows_in_5pct_tails": ext,
    },
    "leaf": {
        "leaf_change_frac_mean": statistics.fmean(LC), "leaf_change_frac_max": max(LC),
        "hidden_by_equal_value_mean": statistics.fmean(HV),
        "tvd_mean": statistics.fmean(tv), "tvd_median": statistics.median(tv), "tvd_max": max(tv),
        "occupied_orig_mean": statistics.fmean(occ_o),
        "occupied_shuf_mean": statistics.fmean(occ_s),
    },
    "zero_input": {"ensemble": zr[0][0], "signature_distinct": len(set(zr[0][1]))},
    "all_one_input": {"ensemble": ov, "signature_distinct": len(set(oid))},
    "runtime_seconds": time.time() - t_start,
}
(HERE / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
print()
print("wrote per_row.csv, per_tree.csv, summary.json")