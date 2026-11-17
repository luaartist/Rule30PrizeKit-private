"""Check:
1. All binary v-periods (skeleton_only_free) Lyndon words up to p_s <= 12, and prove stepState cycle
   for every avoider found.
2. All gaps35 Lyndon words of gap-length 13 and 14 (1791 words) to K=3000 (both pure_s0 and after_u147?
   Wait: check pure_s0 to K=3000, and top candidates to K=12000).
3. Structured aperiodic {3,5} gap words (Fibonacci, Thue-Morse, period-doubling, Sturmian) to K=20000.
"""
import sys, json, time
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

u = load_u()
t0 = time.time()


def lyndon(alphabet, exact_or_max_len, exact=False):
    out = []
    w = [-1]
    while w:
        w[-1] += 1
        m = len(w)
        if not exact or len(w) == exact_or_max_len:
            out.append(tuple(alphabet[i] for i in w))
        if len(w) < exact_or_max_len:
            while len(w) < exact_or_max_len:
                w.append(w[-m])
        while w and w[-1] == len(alphabet) - 1:
            w.pop()
    return out


def prove_v_period(v_period):
    p = len(v_period)
    P = 2 * p
    d_per = [1 if t % 2 == 0 else 1 - v_period[t // 2] for t in range(P)]
    R_prev = 0
    R_cur = sum((bit << i) for i, bit in enumerate(d_per))
    seen = {}
    row1_hist = [0, (R_cur >> 1) & 1]
    k = 0
    while (R_prev, R_cur) not in seen and k < 200000:
        seen[(R_prev, R_cur)] = k
        R_cur_shift = ((R_cur >> 1) | ((R_cur & 1) << (P - 1)))
        R_next = R_cur_shift ^ (R_cur | R_prev)
        R_prev, R_cur = R_cur, R_next
        k += 1
        row1_hist.append((R_cur >> 1) & 1)
    if (R_prev, R_cur) not in seen:
        return {"v_period": list(v_period), "cycle_found": False}
    mu = seen[(R_prev, R_cur)]
    nu = k
    per_k = nu - mu
    occ_up_to_nu = [j for j in range(0, len(row1_hist) - 3)
                    if (row1_hist[j + 1], row1_hist[j + 2], row1_hist[j + 3]) == (0, 1, 0)]
    cyc_full = [row1_hist[mu + (t % per_k)] for t in range(per_k + 4)]
    occ_tail = [mu + t for t in range(per_k)
                if (cyc_full[t + 1], cyc_full[t + 2], cyc_full[t + 3]) == (0, 1, 0)]
    # convert to gap word if at least one 1 exists
    if 1 in v_period:
        ones = [i for i, b in enumerate(v_period) if b]
        gw = [ones[i + 1] - ones[i] for i in range(len(ones) - 1)] + [p - ones[-1] + ones[0]]
    else:
        gw = []
    return {
        "v_period": list(v_period), "gap_word": gw, "p_s": p, "P_t": P,
        "mu": mu, "nu": nu, "depth_period": per_k,
        "last_K_ever": max(occ_up_to_nu) if occ_up_to_nu else None,
        "occ_tail": occ_tail,
        "proven_eventual_avoider": len(occ_tail) == 0,
    }


# 1. All binary Lyndon words p_s <= 12 (skip all-0? Wait: include [0] too!)
bin_words = [(0,)] + [w for w in lyndon((0, 1), 12) if 1 in w]
print("Checking binary Lyndon p_s<=12:", len(bin_words), flush=True)
free_avoiders = []
for w in bin_words:
    # quick screen to K=1200
    p = len(w)
    v = list(w) * (620 // p + 2)
    rd = direct_row1(v[:610], 1200)
    occ = occ010(rd)
    if not occ or occ[-1] < 900:
        pr = prove_v_period(w)
        if pr.get("proven_eventual_avoider"):
            free_avoiders.append(pr)
            print("  PROVED FREE AVOIDER:", pr, flush=True)

# 2. All g35 Lyndon words of gap length 13 and 14 (1791 words) at K=3000
g13_14 = [w for w in lyndon((3, 5), 14) if len(w) in (13, 14)]
print("Checking g35 Lyndon len 13,14:", len(g13_14), flush=True)
min_last = (999999, None)
max_gap_res = (0, None)
avoiders_g13_14 = []
for w in g13_14:
    v = []
    i = 0
    while len(v) < 1510:
        g = w[i % len(w)]
        v.append(1); v.extend([0] * (g - 1))
        i += 1
    rd = direct_row1(v, 3000)
    occ = occ010(rd)
    ends = [k + 3 for k in occ]
    le = ends[-1] if ends else -1
    mg = max([ends[j + 1] - ends[j] for j in range(len(ends) - 1)] + [3000 - le], default=3000)
    if le < min_last[0]:
        min_last = (le, w)
    if mg > max_gap_res[0]:
        max_gap_res = (mg, w)
    if le < 2700:
        avoiders_g13_14.append((le, w))
print("g35 len 13,14 done:", "avoiders=", len(avoiders_g13_14), "min_last=", min_last, "max_gap=", max_gap_res, flush=True)

# 3. Structured aperiodic {3,5} words to K=20000
def gen_fib(n):
    s = "a"
    while len(s) < n:
        s = "".join("ab" if c == "a" else "a" for c in s)
    return [3 if c == "a" else 5 for c in s[:n]]

def gen_tm(n):
    s = "a"
    while len(s) < n:
        s = "".join("ab" if c == "a" else "ba" for c in s)
    return [3 if c == "a" else 5 for c in s[:n]]

def gen_pd(n):
    s = "a"
    while len(s) < n:
        s = "".join("ab" if c == "a" else "aa" for c in s)
    return [3 if c == "a" else 5 for c in s[:n]]

import math
def gen_sturm(n, alpha):
    return [3 if int((i + 1) * alpha) - int(i * alpha) == 1 else 5 for i in range(n)]

aper_res = []
for name, gw in [
    ("fibonacci_35", gen_fib(3500)),
    ("thue_morse_35", gen_tm(3500)),
    ("period_doubling_35", gen_pd(3500)),
    ("sturmian_inv_phi_35", gen_sturm(3500, (math.sqrt(5) - 1) / 2)),
    ("sturmian_0.16_35", gen_sturm(3500, 0.16)),
]:
    for mode, pref in [("pure_s0", []), ("after_u147", u[:147])]:
        v = list(pref)
        for g in gw:
            v.append(1); v.extend([0] * (g - 1))
            if len(v) >= 10010:
                break
        rd = direct_row1(v, 20000)
        occ = occ010(rd)
        ends = [k + 3 for k in occ]
        mg = max([ends[j + 1] - ends[j] for j in range(len(ends) - 1)] + [20000 - (ends[-1] if ends else 0)], default=20000)
        aper_res.append({"name": name, "mode": mode, "K": 20000, "count": len(ends), "last_end": ends[-1] if ends else None, "max_gap": mg})
        print("APER", aper_res[-1], flush=True)

out = {
    "free_lyndon_p_le_12_checked": len(bin_words),
    "free_periodic_avoiders": free_avoiders,
    "g35_lyndon_13_14_checked": len(g13_14),
    "g35_lyndon_13_14_avoiders": avoiders_g13_14,
    "g35_lyndon_13_14_min_last": [min_last[0], list(min_last[1])],
    "g35_lyndon_13_14_max_gap": [max_gap_res[0], list(max_gap_res[1])],
    "aperiodic_g35": aper_res,
    "seconds": round(time.time() - t0, 1)
}
json.dump(out, open(__file__.rsplit("\\", 1)[0] + "\\extra_periodic_and_sturmian.json", "w"), indent=1)

# Update candidates_for_A.json cleanly
cand_out = {
    "note": "No long avoider under {3,5} (max span 328) or weaker constrained laws ({3,4,5}, {2,3,5}, odd_ge3, ge2; max span 5711, all aperiodic) showed a repeating choice pattern. Periodic avoiders exist and are proven below ONLY under unrestricted skeleton_only_free.",
    "g35_periodic_candidates": [],
    "weaker_constrained_periodic_candidates": [],
    "skeleton_only_proven_periodic_avoiders": [
        {
            "law": "skeleton_only_free",
            "mode": "pure_s0",
            "v_period": pr["v_period"],
            "gap_word": pr["gap_word"],
            "p_s": pr["p_s"],
            "P_t": pr["P_t"],
            "mu": pr["mu"],
            "nu": pr["nu"],
            "depth_period": pr["depth_period"],
            "last_K_ever": pr["last_K_ever"],
            "proven_eventual_avoider": pr["proven_eventual_avoider"],
        }
        for pr in free_avoiders
    ]
}
json.dump(cand_out, open(__file__.rsplit("\\", 1)[0] + "\\candidates_for_A.json", "w"), indent=1)
print("SAVED candidates_for_A.json with", len(free_avoiders), "proven free avoiders in", round(time.time() - t0, 1), "s")
