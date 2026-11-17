"""Validate the incremental engine (state_from_v / push_v_free / push_v) against direct packed recon."""
import json, random, sys
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

rng = random.Random(1)
u = load_u()
cases = []
mism_total = 0
compared = 0
def gen(kind, n):
    if kind == "actual":
        return u[:n]
    v = u[:147]
    last = 146 if u[146] else max(i for i in range(147) if u[i])
    law = {"g35": law_gapset((3, 5)), "g345": law_gapset((3, 4, 5)), "ge2": law_ge2whites(), "free": law_free()}[kind]
    while len(v) < n:
        s = len(v)
        al = law(s - last)
        b = rng.choice(al)
        v.append(b)
        if b:
            last = s
    return v
for kind in ["actual", "g35", "g345", "ge2", "free"]:
    for rep in range(3):
        n = 1500
        v = gen(kind, n)
        K = 2 * n - 6
        rd = direct_row1(v + [0] * 4, K)
        # incremental: prefix of 200 then push
        st, rows = state_from_v(v[:200])
        for s in range(200, n):
            st, out = push_v_free(st, v[s])
            rows += out
        m = sum(1 for k in range(min(len(rows), K + 1)) if rows[k] != rd[k])
        compared += min(len(rows), K + 1)
        mism_total += m
        # also check push_v pruning agrees with first 010 in direct row
        Kstart = 401
        st, _ = state_from_v(v[:200])
        stop = None
        for s in range(200, n):
            st, last_d = push_v(st, v[s], Kstart)
            if st is None:
                stop = last_d
                break
        first = [k + 3 for k in occ010(rd) if k + 3 >= Kstart]
        ok_prune = (stop == (first[0] if first else None)) or (stop is None and (not first or first[0] > 2 * n - 1))
        cases.append({"kind": kind, "rep": rep, "depths_compared": min(len(rows), K + 1), "mismatches": m,
                      "prune_stop": stop, "direct_first_010_end": first[0] if first else None, "prune_ok": ok_prune})
        print(cases[-1], flush=True)
res = {"total_depths_compared": compared, "total_mismatches": mism_total,
       "all_prune_ok": all(c["prune_ok"] for c in cases), "cases": cases}
json.dump(res, open(__file__.rsplit("\\", 1)[0] + "\\validate_engine.json", "w"), indent=1)
print("TOTAL", compared, "mismatches", mism_total, "prune_ok", res["all_prune_ok"])
