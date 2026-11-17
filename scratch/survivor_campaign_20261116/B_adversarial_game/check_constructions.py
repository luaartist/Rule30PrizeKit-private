"""Reproduce skeleton-only avoiding construction (FrontierSelectability.limitFree)
and search for periodic avoiders / repeating patterns across laws.

Writes:
  skeleton_avoid_check.json  (verified 010-free skeleton-only constructions)
  periodic_scan_results.json (exhaustive short + sampled longer periodic words across laws)
  candidates_for_A.json      (any long/periodic candidate words for Approach A)
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

u = load_u()
t0 = time.time()

# ---------------------------------------------------------------------------
# 1. Exact reproduction of FrontierSelectability.limitFree (skeleton-only)
# ---------------------------------------------------------------------------
# In FrontierSelectability.lean:
#   step x n selects output target = (!B) && C at depth 2n+1
#   where B = row1[2n-1], C = row1[2n], by setting v(n) = R0 xor target.
# Notice: changing v(n) ONLY affects row1[2n+1] and beyond (recon_free_preserved),
# and flips row1[2n+1] (recon_free_cancel), so trying vb=0 vs vb=1 always hits
# exact target = (!B) && C!

def build_skeleton_avoider(prefix_v, n_total):
    """Continue prefix_v up to length n_total using FrontierSelectability.step."""
    v = list(prefix_v)
    if len(v) == 0:
        v = [0]
    st, rows = state_from_v(v)
    # After v[0..m-1], rows has depths 0..2m-1 (len = 2m).
    # Next free index is n = len(v): sets depth 2n (even, ab=1) and depth 2n+1 (odd, ab=1-vb).
    # Wait: let's match FrontierSelectability.step carefully:
    # At step n, after even bit (depth 2n), we know B = row1[2n-1] and C = row1[2n]!
    # Actually B = row1[2n-1] is already known before v(n), and C = row1[2n] depends ONLY on
    # the even driver bit a(2n) = 1 (not on v(n)!), so BOTH vb=0 and vb=1 give the SAME C = row1[2n]!
    while len(v) < n_total:
        # Advance even bit (ab=1) to get C = row1[2n], or test both vb in (0,1)
        B = st.r2[1]  # row1[2n-1]
        st0, out0 = push_v_free(st, 0)
        st1, out1 = push_v_free(st, 1)
        assert out0[0] == out1[0], "even bit depth 2n must not depend on v(n)"
        C = out0[0]
        target = (1 - B) & C
        assert out0[1] != out1[1], "odd bit depth 2n+1 must flip with v(n)"
        if out0[1] == target:
            v.append(0); st = st0; rows += out0
        else:
            v.append(1); st = st1; rows += out1
    return v, rows


skel_cases = []
for label, pref in [("seed_zero_s1", [0]), ("seed_one_s1", [1]),
                    ("u_empty_147", u[:147]), ("u_empty_500", u[:500])]:
    N = 1500
    v_sk, rows_sk = build_skeleton_avoider(pref, N)
    # Verify via direct_row1
    K = 2 * N - 1
    rd = direct_row1(v_sk + [0] * 4, K)
    assert rd == rows_sk[:K + 1], f"mismatch in {label}"
    occ_all = occ010(rd)
    start_k = 2 * len(pref) + 1  # first controlled depth = 2*len(pref)+1
    occ_after = [k + 3 for k in occ_all if k + 3 >= start_k]
    bl = [i for i, b in enumerate(v_sk) if b and i >= len(pref)]
    gaps_after = [b - a for a, b in zip(bl, bl[1:])]
    gap_hist = {}
    for g in gaps_after:
        gap_hist[g] = gap_hist.get(g, 0) + 1
    # Check if v_sk tail is periodic
    tail = v_sk[len(pref):]
    period_found = None
    for p in range(1, 200):
        if len(tail) > 3 * p and tail[-p:] == tail[-2 * p:-p] == tail[-3 * p:-2 * p]:
            period_found = p
            break
    skel_cases.append({
        "label": label,
        "prefix_len": len(pref),
        "N": N,
        "K_verified": K,
        "controlled_from_depth": start_k,
        "occ010_total": len(occ_all),
        "occ010_ending_ge_controlled": len(occ_after),
        "v_tail_density": round(sum(tail) / len(tail), 4),
        "v_tail_first_40": "".join(map(str, tail[:40])),
        "v_tail_gap_hist_top10": dict(sorted(gap_hist.items(), key=lambda kv: -kv[1])[:10]),
        "v_tail_period_found": period_found,
    })
    print("SKEL", skel_cases[-1], flush=True)

json.dump({"cases": skel_cases}, open(__file__.rsplit("\\", 1)[0] + "\\skeleton_avoid_check.json", "w"), indent=1)


# ---------------------------------------------------------------------------
# 2. Periodic gap word scans (both from s=0 and after u[:147])
# ---------------------------------------------------------------------------
def lyndon(alphabet, max_len):
    out = []
    w = [-1]
    while w:
        w[-1] += 1
        m = len(w)
        out.append(tuple(alphabet[i] for i in w))
        if len(w) < max_len:
            while len(w) < max_len:
                w.append(w[-m])
        while w and w[-1] == len(alphabet) - 1:
            w.pop()
    return out


def eval_periodic(w, K=6000, prefix=None):
    v = list(prefix) if prefix else []
    need_v = K // 2 + 10
    i = 0
    while len(v) < need_v:
        g = w[i % len(w)]
        v.append(1)
        v.extend([0] * (g - 1))
        i += 1
    r = direct_row1(v, K)
    occ = occ010(r)
    ends = [k + 3 for k in occ]
    last_e = ends[-1] if ends else -1
    max_gap = max([ends[j + 1] - ends[j] for j in range(len(ends) - 1)] + [K - last_e], default=K)
    return len(ends), last_e, max_gap


rng = random.Random(20261117)
scan_summary = []
candidates = []

# 2a. g35: all Lyndon len <= 12 (774 words? 1..12 is ~650 words) + random len 13..30, from s=0 AND after u[:147]
ly12 = lyndon((3, 5), 12)
rand_long_g35 = [tuple(rng.choice((3, 5)) for _ in range(L)) for L in [14, 16, 18, 20, 24, 30] for _ in range(80)]
for mode_name, pref in [("pure_s0", None), ("after_u147", u[:147])]:
    words = ly12 + rand_long_g35
    results = []
    for w in words:
        cnt, last_e, mg = eval_periodic(w, K=6000, prefix=pref)
        results.append((last_e, mg, cnt, w))
    results.sort()
    avoiders = [x for x in results if x[0] < 5700]
    by_gap = sorted(results, key=lambda x: -x[1])
    scan_summary.append({
        "law": "gaps35", "mode": mode_name, "n_words": len(words), "K": 6000,
        "n_avoiders_last_lt_5700": len(avoiders),
        "smallest_last_010": [{"last_end": x[0], "max_gap": x[1], "count": x[2], "word": list(x[3])} for x in results[:5]],
        "largest_max_gap": [{"last_end": x[0], "max_gap": x[1], "count": x[2], "word": list(x[3])} for x in by_gap[:5]],
    })
    for x in avoiders[:10]:
        candidates.append({"law": "gaps35", "mode": mode_name, "word": list(x[3]), "K_checked": 6000, "last_end": x[0], "max_gap": x[1]})
    print("SCAN g35", mode_name, "avoiders:", len(avoiders), "smallest_last:", results[0], "max_gap:", by_gap[0], flush=True)

# 2b. Weaker gap sets: check pure_s0 and after_u147 on Lyndon + random longer periodic words, PLUS free (1,2) periodic words!
for label, alpha, mlen, nrand in [
    ("gaps345", (3, 4, 5), 7, 400),
    ("gaps235", (2, 3, 5), 7, 400),
    ("gaps357", (3, 5, 7), 7, 400),
    ("gaps3579", (3, 5, 7, 9), 6, 400),
    ("ge2_sample_3to10", (3, 4, 5, 6, 7, 8, 9, 10), 4, 600),
    ("free_1234", (1, 2, 3, 4), 5, 600),
]:
    words = lyndon(alpha, mlen) + [tuple(rng.choice(alpha) for _ in range(L)) for L in [10, 14, 18, 24] for _ in range(nrand // 4)]
    for mode_name, pref in [("pure_s0", None), ("after_u147", u[:147])]:
        results = []
        for w in words:
            cnt, last_e, mg = eval_periodic(w, K=5000, prefix=pref)
            results.append((last_e, mg, cnt, w))
        results.sort()
        avoiders = [x for x in results if x[0] < 4700]
        # Re-check any avoider to K=20000
        confirmed = []
        for x in avoiders[:20]:
            cnt2, last2, mg2 = eval_periodic(x[3], K=20000, prefix=pref)
            if last2 < 19500:
                confirmed.append((last2, mg2, cnt2, x[3]))
                candidates.append({"law": label, "mode": mode_name, "word": list(x[3]), "K_checked": 20000, "last_end": last2, "max_gap": mg2})
        by_gap = sorted(results, key=lambda x: -x[1])
        scan_summary.append({
            "law": label, "mode": mode_name, "n_words": len(words), "K": 5000,
            "n_avoiders_5000": len(avoiders),
            "n_confirmed_20000": len(confirmed),
            "confirmed": [{"last_end": x[0], "max_gap": x[1], "count": x[2], "word": list(x[3])} for x in confirmed[:10]],
            "smallest_last_010": [{"last_end": x[0], "max_gap": x[1], "count": x[2], "word": list(x[3])} for x in results[:3]],
            "largest_max_gap": [{"last_end": x[0], "max_gap": x[1], "count": x[2], "word": list(x[3])} for x in by_gap[:3]],
        })
        print("SCAN", label, mode_name, "av5k:", len(avoiders), "av20k:", len(confirmed), "top_gap:", by_gap[0][1], flush=True)

json.dump({"summary": scan_summary, "seconds": round(time.time() - t0, 1)},
          open(__file__.rsplit("\\", 1)[0] + "\\periodic_scan_results.json", "w"), indent=1)
json.dump({"candidates": candidates},
          open(__file__.rsplit("\\", 1)[0] + "\\candidates_for_A.json", "w"), indent=1)
print("DONE in", round(time.time() - t0, 1), "s; candidates:", len(candidates))
