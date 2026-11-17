"""Extend ablation & extreme-frequency checks:
1. Extreme random g35 histories: p3=0.0 (all-5 history) and p3=1.0 (all-3 history), plus high-b actual? (No, actual already 100% exhausted to S=20000).
   Wait: also check p3=0.16 (the actual ~16% frequency of 3s in u_empty!) at deep b in [15000, 35000] (500 starts)!
2. Additional ablation laws to test parity vs branching entropy:
   - gaps3579 ({3,5,7,9})
   - odd_ge3 ({3,5,7,9,11,...} — all odd gaps >= 3; same unconstrained entropy sqrt(1.3247)=1.151 as {3,4,5}!)
   - gaps246 ({2,4,6} — all even gaps)
   - gaps456 ({4,5,6})
   For each: run both exhaustive game value (200 starts, span_cap=2000) AND criticality (200 starts, 60 levels, cap=400).
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

u = load_u()


def law_odd_ge3():
    def allowed(dist):
        if dist < 3:
            return (0,)
        if dist % 2 == 1:
            return (0, 1)
        return (0,)
    allowed.name = "odd_ge3"
    return allowed


def run_game(law, v, starts, node_limit=200000, span_cap=2000):
    results = []
    t0 = time.time()
    st, _ = state_from_v(v[:starts[0] + 1])
    pos = starts[0] + 1
    for b in starts:
        while pos <= b:
            st, _ = push_v_free(st, v[pos])
            pos += 1
        s1 = b + 1
        while len(law(s1 - b)) < 2:
            s1 += 1
        Kstart = 2 * s1 + 1
        best = Kstart - 1
        nodes = 0
        cap_hit = False
        stack = [(st, b + 1, b)]
        while stack and nodes < node_limit:
            cst, s, lb = stack.pop()
            for vb in law(s - lb):
                nodes += 1
                nst, reached = push_v(cst, vb, Kstart)
                span_end = reached if nst is not None else reached - 1
                if span_end > best:
                    best = span_end
                if nst is not None:
                    if span_end - Kstart + 1 >= span_cap:
                        cap_hit = True
                        stack = []
                        break
                    stack.append((nst, s + 1, s if vb else lb))
            if cap_hit:
                break
        exhausted = (not stack) and (not cap_hit)
        results.append({
            "black_index": b, "Kstart": Kstart,
            "max_010_free_span": best - Kstart + 1,
            "nodes": nodes, "exhausted": exhausted, "cap_reached": cap_hit
        })
    spans = [x["max_010_free_span"] for x in results]
    spans_s = sorted(spans)
    n = len(spans_s)
    return {
        "law": law.name, "starts": n, "n_exhausted": sum(x["exhausted"] for x in results),
        "n_cap_reached": sum(x["cap_reached"] for x in results),
        "mean_span": round(sum(spans) / n, 2),
        "p50": spans_s[n // 2], "p90": spans_s[int(0.9 * n)],
        "max_span": spans_s[-1],
        "max_span_among_exhausted": max([x["max_010_free_span"] for x in results if x["exhausted"]], default=None),
        "max_nodes": max(x["nodes"] for x in results),
        "seconds": round(time.time() - t0, 1),
    }, results


def run_crit(law, v, starts, levels=60, cap=400, seed=11):
    rng = random.Random(seed)
    alive_sum = [0.0] * (levels + 1)
    words_sum = [0.0] * (levels + 1)
    extinct_level = []
    t0 = time.time()
    st, _ = state_from_v(v[:starts[0] + 1])
    pos = starts[0] + 1
    for b in starts:
        while pos <= b:
            st, _ = push_v_free(st, v[pos])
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
            words_sum[L] += sum(wcount.values())
            if not level and ext is None:
                ext = L
            s = b + 1 + L
            if level:
                nxt = []
                for (cst, lb) in level:
                    for vb in law(s - lb):
                        nst, _ = push_v(cst, vb, Kstart)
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
    words_mean = [x / n for x in words_sum]
    def rate(arr, lo, hi):
        if arr[hi] <= 0 or arr[lo] <= 0:
            return None
        return (arr[hi] / arr[lo]) ** (1.0 / (2 * (hi - lo)))
    fits = {f"{lo}-{hi}": {"alive_per_depth": rate(alive_mean, lo, hi), "words_per_depth": rate(words_mean, lo, hi)}
            for (lo, hi) in [(10, 25), (15, 35), (20, 50), (30, 60)]}
    return {
        "law": law.name, "starts": n, "levels": levels,
        "n_extinct": sum(e is not None for e in extinct_level),
        "max_extinct_level": max([e for e in extinct_level if e is not None], default=None),
        "growth_fits": fits, "seconds": round(time.time() - t0, 1)
    }


def make_rand_g35(p3, bmax, seed):
    rng = random.Random(seed)
    v = u[:147]
    while len(v) < bmax + 10:
        g = 3 if rng.random() < p3 else 5
        v += [0] * (g - 1) + [1]
    return v


out = {"extreme_g35": [], "ablation_extra": []}
law35 = law_gapset((3, 5))

# 1. Extreme p3=0.0, p3=1.0, and deep p3=0.16
for label, p3, blo, bhi, nst in [
    ("rand:0.0_all5", 0.0, 146, 12000, 1000),
    ("rand:1.0_all3", 1.0, 146, 12000, 1000),
    ("rand:0.16_deep", 0.16, 15000, 35000, 500),
]:
    v = make_rand_g35(p3, bhi, 99)
    rng = random.Random(99)
    blacks = [i for i in range(len(v)) if v[i] and blo <= i <= bhi]
    starts = sorted(rng.sample(blacks, min(nst, len(blacks))))
    summ, _ = run_game(law35, v, starts, node_limit=1000000, span_cap=5000)
    summ["source"] = label
    summ["b_range"] = [blo, bhi]
    out["extreme_g35"].append(summ)
    print("EXTREME", summ, flush=True)

# 2. Extra ablation laws on actual u_empty starts
rng = random.Random(3)
blacks_act = [i for i in range(len(u)) if u[i] and 146 <= i <= 19000]
starts_act = sorted(rng.sample(blacks_act, 200))
for lw in [law_gapset((3, 5, 7, 9)), law_odd_ge3(), law_gapset((2, 4, 6)), law_gapset((4, 5, 6))]:
    gsumm, _ = run_game(lw, u, starts_act, node_limit=200000, span_cap=2000)
    csumm = run_crit(lw, u, starts_act[:150], levels=60, cap=400, seed=11)
    out["ablation_extra"].append({"game": gsumm, "crit": csumm})
    print("EXTRA_GAME", gsumm, flush=True)
    print("EXTRA_CRIT", csumm, flush=True)

json.dump(out, open(__file__.rsplit("\\", 1)[0] + "\\extend_laws.json", "w"), indent=1)
