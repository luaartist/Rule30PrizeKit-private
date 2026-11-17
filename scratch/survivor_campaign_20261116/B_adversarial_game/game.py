"""Exhaustive game value under a law.

Start = state just after a black of v at index b (b>=146), with the history v(0..b] either the
actual u_empty prefix or a random gap-law history.  The adversary then picks every subsequent
v(s) among the law's allowed values.  Kstart = 2*s1+1 where s1 = first s > b with >1 allowed value
(first row-1 depth the adversary can influence).  We DFS the full tree, pruning a branch at the
first row-1 010 window whose last depth >= Kstart.  Span = (last 010-free depth reached) - Kstart + 1.
Exhausted=True means the whole tree was enumerated: then 'max span' is an exact finite statement:
EVERY law-continuation from this history has a row-1 010 ending at depth <= Kstart + span + 1... (see REPORT).
A branch reaching SPAN_CAP is recorded as 'cap_reached' (tree NOT exhausted).

usage: python game.py LAW SOURCE NSTARTS NODE_LIMIT SPAN_CAP SEED BMIN BMAX OUTNAME
  LAW in g35 g345 g235 ge2 free g3456 ...  (gNNN = gap set digits)
  SOURCE: actual | rand:<p3>  (p3 = prob of choosing the smallest gap when generating random history;
          random history uses the law g35 from s=146 unless LAW is a gap set, then that law)
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

LAW, SOURCE, NST, NODE_LIMIT, SPAN_CAP, SEED, BMIN, BMAX, OUT = sys.argv[1:10]
NST, NODE_LIMIT, SPAN_CAP, SEED, BMIN, BMAX = map(int, (NST, NODE_LIMIT, SPAN_CAP, SEED, BMIN, BMAX))


def mklaw(name):
    if name == "ge2":
        return law_ge2whites()
    if name == "free":
        return law_free()
    assert name[0] == "g"
    return law_gapset(tuple(int(c) for c in name[1:]))


law = mklaw(LAW)
rng = random.Random(SEED)
u = load_u()

# ---------- history ----------
if SOURCE == "actual":
    v = u[:]
    hist_name = "actual"
else:
    p3 = float(SOURCE.split(":")[1])
    hl = law_gapset((3, 5))
    v = u[:147]
    last = 146
    while len(v) < BMAX + 10:
        g = 3 if rng.random() < p3 else 5
        v += [0] * (g - 1) + [1]
        last += g
    hist_name = SOURCE
blacks = [i for i in range(len(v)) if v[i] and BMIN <= i <= BMAX and i >= 146]
starts = sorted(rng.sample(blacks, min(NST, len(blacks))))


def last_black_before(vv, s):
    j = s - 1
    while not vv[j]:
        j -= 1
    return j


results = []
t0 = time.time()
st, rows = state_from_v(v[:starts[0] + 1])
pos = starts[0] + 1
for b in starts:
    while pos <= b:
        st, _ = push_v_free(st, v[pos]); pos += 1
    # first choice index
    s1 = b + 1
    while len(law(s1 - b)) < 2:
        s1 += 1
    Kstart = 2 * s1 + 1
    best = Kstart - 1
    best_path = []
    nodes = 0
    cap_hit = None
    # DFS stack entries: (state, s, last_black, path)
    stack = [(st, b + 1, b, ())]
    while stack and nodes < NODE_LIMIT:
        cst, s, lb, path = stack.pop()
        al = law(s - lb)
        for vb in al:
            nodes += 1
            nst, reached = push_v(cst, vb, Kstart)
            span_end = reached if nst is not None else reached - 1
            if span_end > best:
                best = span_end
                best_path = path + (vb,)
            if nst is not None:
                if span_end - Kstart + 1 >= SPAN_CAP:
                    cap_hit = path + (vb,)
                    stack = []
                    break
                stack.append((nst, s + 1, s if vb else lb, path + (vb,)))
        if cap_hit is not None:
            break
    exhausted = (not stack) and cap_hit is None
    # gap word of best path
    seq = [b] + [b + 1 + i for i, x in enumerate(best_path) if x]
    gw = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
    results.append({"black_index": b, "Kstart": Kstart, "max_010_free_span": best - Kstart + 1,
                    "nodes": nodes, "exhausted": exhausted, "cap_reached": cap_hit is not None,
                    "best_gap_word": gw if len(gw) <= 400 else gw[:400]})
spans = [x["max_010_free_span"] for x in results]
summary = {"law": law.name, "source": hist_name, "starts": len(starts), "node_limit": NODE_LIMIT, "span_cap": SPAN_CAP,
           "b_range": [BMIN, BMAX], "seed": SEED,
           "n_exhausted": sum(x["exhausted"] for x in results), "n_cap_reached": sum(x["cap_reached"] for x in results),
           "max_span": max(spans), "mean_span": round(sum(spans) / len(spans), 2),
           "max_span_among_exhausted": max([x["max_010_free_span"] for x in results if x["exhausted"]], default=None),
           "max_nodes": max(x["nodes"] for x in results),
           "span_histogram": {s: spans.count(s) for s in sorted(set(spans))},
           "seconds": round(time.time() - t0, 1)}
print(json.dumps({k: v_ for k, v_ in summary.items() if k != "span_histogram"}))
json.dump({"summary": summary, "results": results}, open(__file__.rsplit("\\", 1)[0] + "\\" + OUT, "w"), indent=1)
