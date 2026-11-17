"""Empirical criticality of the adversary's game tree.

For a law and N actual-history starts (black index b), BFS the tree of law-continuations level by level
(level = s offset from b+1, 2 row-1 depths per level), killing a branch at the first row-1 010 ending at
depth >= Kstart.  Records mean number of alive branches per level.  If alive count at a level exceeds CAP,
a uniform subsample of CAP is kept and a multiplicative weight tracks the true count estimate.
Compare with the unconstrained count of law-words (survival-free growth) to estimate the effective
offspring mean per depth  m = (alive growth per level)^(1/2).

usage: python criticality.py LAW NSTARTS LEVELS CAP SEED OUT
"""
import sys, json, time, random, math
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

LAW, NST, LEVELS, CAP, SEED, OUT = sys.argv[1:7]
NST, LEVELS, CAP, SEED = map(int, (NST, LEVELS, CAP, SEED))


def mklaw(name):
    if name == "ge2":
        return law_ge2whites()
    if name == "free":
        return law_free()
    return law_gapset(tuple(int(c) for c in name[1:]))


law = mklaw(LAW)
rng = random.Random(SEED)
u = load_u()
blacks = [i for i in range(len(u)) if u[i] and 146 <= i <= 18000]
starts = sorted(rng.sample(blacks, min(NST, len(blacks))))
alive_sum = [0.0] * (LEVELS + 1)
words_sum = [0.0] * (LEVELS + 1)
extinct_level = []
t0 = time.time()
st, _ = state_from_v(u[:starts[0] + 1]); pos = starts[0] + 1
for b in starts:
    while pos <= b:
        st, _ = push_v_free(st, u[pos]); pos += 1
    s1 = b + 1
    while len(law(s1 - b)) < 2:
        s1 += 1
    Kstart = 2 * s1 + 1
    level = [(st, b)]  # (state, last black)
    weight = 1.0
    wcount = {b: 1}  # unconstrained word counts keyed by last black (dist)
    ext = None
    for L in range(LEVELS + 1):
        alive_sum[L] += weight * len(level)
        words_sum[L] += sum(wcount.values())
        if not level:
            if ext is None:
                ext = L
            continue
        s = b + 1 + L
        nxt = []
        for (cst, lb) in level:
            for vb in law(s - lb):
                nst, _ = push_v(cst, vb, Kstart)
                if nst is not None:
                    nxt.append((nst, s if vb else lb))
        nw = {}
        for lb, c in wcount.items():
            for vb in law(s - lb):
                k = s if vb else lb
                nw[k] = nw.get(k, 0) + c
        wcount = nw
        if len(nxt) > CAP:
            weight *= len(nxt) / CAP
            nxt = rng.sample(nxt, CAP)
        level = nxt
    extinct_level.append(ext)
n = len(starts)
alive_mean = [x / n for x in alive_sum]
words_mean = [x / n for x in words_sum]
# growth estimates over the window where alive_mean is not tiny
def rate(arr, lo, hi):
    if arr[hi] <= 0 or arr[lo] <= 0:
        return None
    return (arr[hi] / arr[lo]) ** (1.0 / (2 * (hi - lo)))  # per row-1 depth
fit = {}
for (lo, hi) in [(5, 15), (10, 25), (15, 35), (20, 50), (30, 70)]:
    if hi <= LEVELS:
        fit[f"{lo}-{hi}"] = {"alive_per_depth": rate(alive_mean, lo, hi), "words_per_depth": rate(words_mean, lo, hi)}
out = {"law": law.name, "starts": n, "levels": LEVELS, "cap": CAP,
       "n_extinct_within_levels": sum(e is not None for e in extinct_level),
       "max_extinct_level": max([e for e in extinct_level if e is not None], default=None),
       "growth_fits": fit, "alive_mean": alive_mean, "words_mean": words_mean,
       "seconds": round(time.time() - t0, 1)}
print(json.dumps({k: out[k] for k in ("law", "starts", "n_extinct_within_levels", "max_extinct_level", "growth_fits", "seconds")}))
json.dump(out, open(__file__.rsplit("\\", 1)[0] + "\\" + OUT, "w"), indent=1)
