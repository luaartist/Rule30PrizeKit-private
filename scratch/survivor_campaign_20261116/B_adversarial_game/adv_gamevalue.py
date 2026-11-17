"""Game-value-guided full-history adversary for gaps {3,5}.

Instead of maximizing backward 010-free run, directly optimizes the FUTURE exact
minimax game value GV(st, b) = max_010_free_span achievable from (st, b) under gaps {3,5}.
At each step, from a beam of black-ending states (v[b]=1), expands 2 blacks ahead
(4 combinations: (3,3), (3,5), (5,3), (5,5)), computes exact GV(st', b') via exhaustive DFS
(with safety cap), and keeps top W//2 by (GV, tree_nodes) + W//2 diverse states.
Also tracks best_GV by b-bucket and checks for unbounded growth vs bounded ceiling.

usage: python adv_gamevalue.py W NGEN SEED OUT
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

W, NGEN, SEED, OUT = sys.argv[1:5]
W, NGEN, SEED = int(W), int(NGEN), int(SEED)

rng = random.Random(SEED)
u = load_u()
S0 = 147
assert u[146] == 1
st0, _ = state_from_v(u[:S0])


def exact_gv(st, b, node_limit=200000, span_cap=5000):
    """Exact exhaustive DFS from black index b (v[b]=1) under gaps {3,5}."""
    Kstart = 2 * (b + 3) + 1
    best = Kstart - 1
    best_path = ()
    nodes = 0
    cap_hit = False
    stack = [(st, b + 1, b, ())]
    while stack and nodes < node_limit:
        cst, s, lb, path = stack.pop()
        dist = s - lb
        al = (0, 1) if dist == 3 else ((1,) if dist == 5 else (0,))
        for vb in al:
            nodes += 1
            nst, reached = push_v(cst, vb, Kstart)
            span_end = reached if nst is not None else reached - 1
            if span_end > best:
                best = span_end
                best_path = path + (vb,)
            if nst is not None:
                if span_end - Kstart + 1 >= span_cap:
                    cap_hit = True
                    stack = []
                    break
                stack.append((nst, s + 1, s if vb else lb, path + (vb,)))
    exhausted = (not stack) and (not cap_hit)
    return best - Kstart + 1, nodes, exhausted, best_path


gv0, nodes0, exh0, path0 = exact_gv(st0, 146)
# state item: (gv, nodes, b, st, hist_gaps_linked, exh, best_path)
beam = [(gv0, nodes0, 146, st0, None, exh0, path0)]

best_overall = beam[0]
best_by_b_bucket = {}
BUCKET = 500
t0 = time.time()
log = []

for gen in range(NGEN):
    nxt_map = {}
    for (_, _, b, st, hist, _, _) in beam:
        for g1 in (3, 5):
            st1 = st
            for vb in [0] * (g1 - 1) + [1]:
                st1, _ = push_v_free(st1, vb)
            b1 = b + g1
            h1 = (hist, g1)
            # Also evaluate 1-step? Better: evaluate 2-step (g1, g2) and record 1-step best too
            for g2 in (3, 5):
                st2 = st1
                for vb in [0] * (g2 - 1) + [1]:
                    st2, _ = push_v_free(st2, vb)
                b2 = b1 + g2
                h2 = (h1, g2)
                key = (st2.Dm1, st2.Dm2, b2)
                if key not in nxt_map:
                    gv, nd, exh, bp = exact_gv(st2, b2)
                    nxt_map[key] = (gv, nd, b2, st2, h2, exh, bp)
    nxt = list(nxt_map.values())
    rng.shuffle(nxt)
    nxt.sort(key=lambda x: (x[0], x[1]), reverse=True)
    if len(nxt) <= W:
        beam = nxt
    else:
        w_top = (3 * W) // 4
        beam = nxt[:w_top] + rng.sample(nxt[w_top:], W - w_top)

    for item in beam:
        gv, nd, b = item[0], item[1], item[2]
        bk = (b // BUCKET) * BUCKET
        if gv > best_by_b_bucket.get(bk, (-1,))[0]:
            best_by_b_bucket[bk] = (gv, nd, b)
        if (gv, nd) > (best_overall[0], best_overall[1]):
            best_overall = item

    if (gen + 1) % 50 == 0 or gen == NGEN - 1:
        top = beam[0]
        log.append({
            "gen": gen + 1, "b_top": top[2], "gv_top": top[0], "nodes_top": top[1],
            "best_gv": best_overall[0], "best_b": best_overall[2], "best_nodes": best_overall[1],
            "any_non_exhausted": any(not x[5] for x in beam),
            "t": round(time.time() - t0, 1)
        })
        print(log[-1], flush=True)


def unpack_gaps(h):
    out = []
    while h is not None:
        h, g = h
        out.append(g)
    return out[::-1]


# Verify best_overall by direct_row1
bgv, bnd, bb, bst, bhist, bexh, bpath = best_overall
hist_gaps = unpack_gaps(bhist)
v = u[:S0]
for g in hist_gaps:
    v.extend([0] * (g - 1) + [1])
assert len(v) == bb + 1
# Append winning path
v_full = v + list(bpath) + [0] * 6
Kstart = 2 * (bb + 3) + 1
Kend = Kstart + bgv - 1
rd = direct_row1(v_full, Kend + 4)
occ = [k + 3 for k in occ010(rd) if k + 3 >= Kstart]
verified_span = (occ[0] - 1 - Kstart + 1) if occ else (Kend - Kstart + 1)
# Note: direct verification checks NO 010 in [Kstart, Kend]
no_010_in_span = all(e > Kend for e in occ)
# Also verify gap law on prefix + winning path
bl = [i for i in range(146, len(v) + len(bpath)) if (v + list(bpath))[i]]
all_gaps = [b - a for a, b in zip(bl, bl[1:])]
gaps_ok = all(g in (3, 5) for g in all_gaps)

out = {
    "W": W, "NGEN": NGEN, "SEED": SEED,
    "best_gv": bgv, "best_nodes": bnd, "best_b": bb, "best_Kstart": Kstart,
    "best_exhausted": bexh, "verified_no_010_in_span": no_010_in_span,
    "direct_first_010_after_Kstart": occ[0] if occ else None,
    "gaps_in_3_5": gaps_ok,
    "hist_gaps_tail": hist_gaps[-80:],
    "winning_path_gaps": [b - a for a, b in zip([bb] + [bb + 1 + i for i, x in enumerate(bpath) if x],
                                                 [bb + 1 + i for i, x in enumerate(bpath) if x])],
    "best_by_b_bucket": {str(k): v for k, v in sorted(best_by_b_bucket.items())},
    "log": log,
    "seconds": round(time.time() - t0, 1)
}
print(json.dumps({k: out[k] for k in ("best_gv", "best_nodes", "best_b", "best_exhausted", "verified_no_010_in_span", "gaps_in_3_5", "seconds")}))
json.dump(out, open(__file__.rsplit("\\", 1)[0] + "\\" + OUT, "w"), indent=1)
