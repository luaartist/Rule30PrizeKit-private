"""Full-history adversary (beam search).

The adversary controls the ENTIRE {3,5} gap sequence after the actual prefix u_empty[0..146]
(v(146)=1 is the first black of the gap regime per the fact sheet; we keep u[0..146] inclusive).
Beam over s: each beam element = (engine state, last black, run, run_start, history node).
run = (current row-1 depth) - (last depth of the most recent row-1 010 window); 010 windows are
detected over ALL depths >= 2*147.  Keep the W elements with largest run (random tie-break; diversity
by also keeping a few random others).  Record, per depth bucket, the best run ever observed ending in
that bucket, and the overall record with its full gap word, which is re-verified by direct recon.

usage: python beam.py LAW W SMAX SEED OUT
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

LAW, W, SMAX, SEED, OUT = sys.argv[1:6]
W, SMAX, SEED = int(W), int(SMAX), int(SEED)
law = law_gapset(tuple(int(c) for c in LAW[1:])) if LAW[0] == "g" else (law_ge2whites() if LAW == "ge2" else law_free())
rng = random.Random(SEED)
u = load_u()
S0 = 147  # adversary controls v(s) for s >= 147
assert u[146] == 1
st, rows = state_from_v(u[:S0])
last010 = max(k + 3 for k in occ010(rows))
# history: linked tuples (parent, s) for blacks
beam = [(st, 146, st.n - 1 - last010, None)]
best_by_bucket = {}
record = (0, None, None)  # (run, end depth, hist)
t0 = time.time()
BUCKET = 1000
log = []
for s in range(S0, SMAX):
    nxt = []
    for (cst, lb, run, hist) in beam:
        for vb in law(s - lb):
            nst, out = push_v_free(cst, vb)
            a2, a1 = cst.r2
            seq = [a2, a1] + out
            r = run
            for j in range(2):
                if seq[j] == 0 and seq[j + 1] == 1 and seq[j + 2] == 0:
                    r = 1 - j  # window ended at depth n+j+1 ; run = remaining depths after it
                else:
                    pass
            # recompute run precisely: depths added are n+1-1 = cst.n, cst.n+1 (row-1 depths)
            d0 = cst.n  # row-1 depth of first new bit
            r = run + 2
            if seq[0] == 0 and seq[1] == 1 and seq[2] == 0:
                r = 1  # last 010 ended at d0; current depth d0+1 -> run 1
            if seq[1] == 0 and seq[2] == 1 and seq[3] == 0:
                r = 0
            nh = (hist, s) if vb else hist
            nxt.append((nst, s if vb else lb, r, nh))
    rng.shuffle(nxt)
    nxt.sort(key=lambda x: -x[2])
    beam = nxt[:W]
    top = beam[0]
    depth = 2 * s + 1
    bk = depth // BUCKET
    if top[2] > best_by_bucket.get(bk, (-1,))[0]:
        best_by_bucket[bk] = (top[2], depth)
    if top[2] > record[0]:
        record = (top[2], depth, top[3])
    if s % 500 == 0:
        log.append({"s": s, "depth": depth, "top_run": top[2], "record": record[0], "t": round(time.time() - t0, 1)})
        print(log[-1], flush=True)


def hist_blacks(h):
    out = []
    while h is not None:
        h, s = h
        out.append(s)
    return out[::-1]


# verify the record by direct recon
rec_run, rec_end, rec_hist = record
bl = hist_blacks(rec_hist)
v = u[:S0] + [0] * (rec_end // 2 + 10 - S0)
for s in bl:
    v[s] = 1
gaps = [b - a for a, b in zip([146] + bl, bl)]
rd = direct_row1(v, rec_end)
occ = [k + 3 for k in occ010(rd)]
last_before = max([e for e in occ if e <= rec_end])
verified_run = rec_end - last_before
law_ok = all(law(g) and 1 in law(g) for g in gaps)
res = {"law": law.name, "W": W, "SMAX": SMAX, "seed": SEED,
       "record_run": rec_run, "record_end_depth": rec_end, "record_start_depth": rec_end - rec_run + 1,
       "verified_run_direct_recon": verified_run, "gaps_in_law": law_ok,
       "record_gap_word_tail": gaps[-80:],
       "best_by_bucket": {str(k * BUCKET): v_ for k, v_ in sorted(best_by_bucket.items())},
       "log": log, "seconds": round(time.time() - t0, 1)}
print(json.dumps({k: res[k] for k in ("record_run", "record_end_depth", "verified_run_direct_recon", "gaps_in_law", "best_by_bucket")}))
json.dump(res, open(__file__.rsplit("\\", 1)[0] + "\\" + OUT, "w"), indent=1)
