"""Extended criticality measurement across 2-gap and 3-gap sets (fixing post-extinction wcount freeze).

Measures:
  - alive_mean[L]: expected number of surviving branches at level L (depth 2L from start)
  - surv_prob[L]: fraction of starts still alive at level L
  - words_mean[L]: exact mean unconstrained word count at level L (updated even after tree extinction)
  - growth_fits: per-depth growth rates of alive_mean, words_mean, surv_prob, and implied survival factor q_surv = alive/words
"""
import json
import sys
import time
import random
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib


def mklaw(name):
    if name == "ge2":
        return lib.law_ge2whites()
    if name == "free":
        return lib.law_free()
    assert name[0] == "g"
    return lib.law_gapset(tuple(int(c) for c in name[1:]))


def run_law(law_name, nst=120, levels=50, cap=400, seed=1):
    law = mklaw(law_name)
    rng = random.Random(seed)
    u = lib.load_u()
    blacks = [i for i in range(len(u)) if u[i] and 146 <= i <= 18000]
    starts = sorted(rng.sample(blacks, min(nst, len(blacks))))
    alive_sum = [0.0] * (levels + 1)
    surv_cnt = [0] * (levels + 1)
    words_sum = [0.0] * (levels + 1)
    extinct_level = []
    t0 = time.time()
    st, _ = lib.state_from_v(u[:starts[0] + 1])
    pos = starts[0] + 1
    for b in starts:
        while pos <= b:
            st, _ = lib.push_v_free(st, u[pos])
            pos += 1
        s1 = b + 1
        while len(law(s1 - b)) < 2:
            s1 += 1
        Kstart = 2 * s1 + 1
        level = [(st, b)]
        weight = 1.0
        wcount = {b: 1}
        ext = None
        for L in range(levels + 1):
            alive_sum[L] += weight * len(level)
            if level:
                surv_cnt[L] += 1
            elif ext is None:
                ext = L
            words_sum[L] += sum(wcount.values())
            s = b + 1 + L
            if level:
                nxt = []
                for (cst, lb) in level:
                    for vb in law(s - lb):
                        nst, _ = lib.push_v(cst, vb, Kstart)
                        if nst is not None:
                            nxt.append((nst, s if vb else lb))
                if len(nxt) > cap:
                    weight *= len(nxt) / cap
                    nxt = rng.sample(nxt, cap)
                level = nxt
            nw = {}
            for lb, c in wcount.items():
                for vb in law(s - lb):
                    k = s if vb else lb
                    nw[k] = nw.get(k, 0) + c
            wcount = nw
        extinct_level.append(ext)
    n = len(starts)
    alive_mean = [x / n for x in alive_sum]
    surv_prob = [c / n for c in surv_cnt]
    words_mean = [x / n for x in words_sum]

    def rate(arr, lo, hi):
        if arr[hi] <= 0 or arr[lo] <= 0:
            return None
        return (arr[hi] / arr[lo]) ** (1.0 / (2 * (hi - lo)))

    fit = {}
    for (lo, hi) in [(5, 15), (10, 25), (15, 35), (20, 50)]:
        if hi <= levels:
            a_r = rate(alive_mean, lo, hi)
            w_r = rate(words_mean, lo, hi)
            s_r = rate(surv_prob, lo, hi)
            fit[f"{lo}-{hi}"] = {
                "alive_per_depth": a_r,
                "words_per_depth": w_r,
                "surv_per_depth": s_r,
                "q_surv_implied": (a_r / w_r) if (a_r and w_r) else None,
            }
    return {
        "law": law.name,
        "law_code": law_name,
        "starts": n,
        "levels": levels,
        "cap": cap,
        "n_extinct_within_levels": sum(e is not None for e in extinct_level),
        "max_extinct_level": max([e for e in extinct_level if e is not None], default=None),
        "surv_prob_end": surv_prob[-1],
        "alive_mean_end": alive_mean[-1],
        "growth_fits": fit,
        "alive_mean": alive_mean,
        "surv_prob": surv_prob,
        "words_mean": words_mean,
        "seconds": round(time.time() - t0, 2),
    }


def main():
    laws = sys.argv[1:] if len(sys.argv) > 1 else [
        "g35", "g23", "g36", "g37", "g38", "g57",
        "g345", "g357", "g456", "g356", "g346", "g235", "ge2"
    ]
    all_res = {}
    for ln in laws:
        r = run_law(ln, nst=120, levels=50, cap=400, seed=1)
        all_res[ln] = r
        f20 = r["growth_fits"].get("20-50", {})
        print(
            f"{ln:6s} ({r['law']:21s}) ext={r['n_extinct_within_levels']:3d}/120 "
            f"alive_r={f20.get('alive_per_depth') or 0:.4f} "
            f"words_r={f20.get('words_per_depth') or 0:.4f} "
            f"q_surv={f20.get('q_surv_implied') or 0:.4f} "
            f"t={r['seconds']}s",
            flush=True,
        )
    dest = Path(__file__).resolve().parent / "crit_ext_summary.json"
    dest.write_text(json.dumps(all_res, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
