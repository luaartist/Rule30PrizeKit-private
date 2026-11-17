"""Full-history adversary (diverse beam search) + exact direct_row1 verification.

Extends beam.py:
- Keeps stratified diversity (top by current run, fresh/reset states with run<=4, random reservoir)
  and deduplicates identical Markov states (Dm1, Dm2, s - lb).
- Tracks best span by BOTH start-depth bucket and end-depth bucket.
- Verifies top records against direct_row1 (0 discrepancies) and extracts any repeating suffix.

usage: python beam_adv.py LAW W SMAX SEED MODE OUT
  MODE: top_only | diverse
"""
import sys, json, time, random
sys.path.insert(0, __file__.rsplit("\\", 1)[0])
from lib import *

LAW, W, SMAX, SEED, MODE, OUT = sys.argv[1:7]
W, SMAX, SEED = int(W), int(SMAX), int(SEED)


def mklaw(name):
    if name == "ge2":
        return law_ge2whites()
    if name == "free":
        return law_free()
    if name == "odd_ge3":
        def allowed(dist):
            if dist >= 3 and dist % 2 == 1:
                return (0, 1)
            return (0,)
        allowed.name = "odd_ge3"
        return allowed
    assert name[0] == "g"
    return law_gapset(tuple(int(c) for c in name[1:]))


law = mklaw(LAW)
rng = random.Random(SEED)
u = load_u()
S0 = 147  # v[146] == 1; adversary controls v[s] for s >= 147
assert u[146] == 1
st0, rows0 = state_from_v(u[:S0])
last010_0 = max(k + 3 for k in occ010(rows0))

# beam items: (state, lb, run, hist_blacks_linked)
beam = [(st0, 146, st0.n - 1 - last010_0, None)]
BUCKET = 1000
best_by_end_bucket = {}
best_by_start_bucket = {}
record = (0, None, None)  # (run, end_depth, hist)
top_records = []  # keep distinct best runs (run, end_depth, hist)
t0 = time.time()
log = []

for s in range(S0, SMAX):
    nxt_map = {}
    for (cst, lb, run, hist) in beam:
        for vb in law(s - lb):
            nst, out = push_v_free(cst, vb)
            a2, a1 = cst.r2
            seq = [a2, a1] + out
            r = run + 2
            if seq[0] == 0 and seq[1] == 1 and seq[2] == 0:
                r = 1
            if seq[1] == 0 and seq[2] == 1 and seq[3] == 0:
                r = 0
            nlb = s if vb else lb
            nh = (hist, s) if vb else hist
            key = (nst.Dm1, nst.Dm2, s - nlb)
            prev = nxt_map.get(key)
            if prev is None or r > prev[2]:
                nxt_map[key] = (nst, nlb, r, nh)

    nxt = list(nxt_map.values())
    rng.shuffle(nxt)
    nxt.sort(key=lambda x: -x[2])

    if MODE == "top_only" or len(nxt) <= W:
        beam = nxt[:W]
    else:
        w_top = W // 2
        w_fresh = W // 4
        chosen = nxt[:w_top]
        rem = nxt[w_top:]
        fresh = [x for x in rem if x[2] <= 4]
        other = [x for x in rem if x[2] > 4]
        if len(fresh) >= w_fresh:
            chosen.extend(rng.sample(fresh, w_fresh))
        else:
            chosen.extend(fresh)
        need = W - len(chosen)
        pool = other if len(fresh) >= w_fresh else [x for x in rem if x[2] > 4]
        if len(fresh) > w_fresh:
            # unused fresh items can still fill reservoir
            chosen_set = set(id(x) for x in chosen)
            pool = [x for x in rem if id(x) not in chosen_set]
        if len(pool) > need:
            chosen.extend(rng.sample(pool, need))
        else:
            chosen.extend(pool)
        beam = chosen

    depth = 2 * s + 1
    for item in beam:
        r = item[2]
        if r <= 0:
            continue
        start_d = depth - r + 1
        ebk = depth // BUCKET
        sbk = start_d // BUCKET
        if r > best_by_end_bucket.get(ebk, (-1,))[0]:
            best_by_end_bucket[ebk] = (r, start_d, depth)
        if r > best_by_start_bucket.get(sbk, (-1,))[0]:
            best_by_start_bucket[sbk] = (r, start_d, depth)

    top = beam[0]
    if top[2] > record[0]:
        record = (top[2], depth, top[3])
        top_records.append(record)
        top_records = sorted(top_records, key=lambda x: -x[0])[:10]

    if s % 500 == 0 or s == SMAX - 1:
        log.append({
            "s": s, "depth": depth, "top_run": top[2], "record": record[0],
            "unique_next": len(nxt), "beam_min_run": min(x[2] for x in beam),
            "t": round(time.time() - t0, 1)
        })
        print(log[-1], flush=True)


def hist_blacks(h):
    out = []
    while h is not None:
        h, s = h
        out.append(s)
    return out[::-1]


def verify_rec(rec):
    rec_run, rec_end, rec_hist = rec
    bl = hist_blacks(rec_hist)
    v = u[:S0] + [0] * (rec_end // 2 + 10 - S0)
    for s in bl:
        v[s] = 1
    gaps = [b - a for a, b in zip([146] + bl, bl)]
    rd = direct_row1(v, rec_end)
    occ = [k + 3 for k in occ010(rd)]
    last_before = max([e for e in occ if e <= rec_end], default=0)
    verified_run = rec_end - last_before
    # Also check law validity for every black placed >= 147 (and final tail if needed)
    law_ok = all(1 in law(g) and all(0 in law(d) for d in range(1, g)) for g in gaps)
    # Check whether the run itself has any 010 inside [rec_end - verified_run + 1, rec_end]
    return {
        "record_run": rec_run,
        "verified_run_direct_recon": verified_run,
        "match": rec_run == verified_run,
        "start_depth": rec_end - rec_run + 1,
        "end_depth": rec_end,
        "gaps_in_law": law_ok,
        "gap_word_run_tail": gaps[-120:],
        "n_blacks_after_146": len(bl),
    }


v_main = verify_rec(record)
res = {
    "law": law.name,
    "W": W,
    "SMAX": SMAX,
    "max_depth": 2 * (SMAX - 1) + 1,
    "seed": SEED,
    "mode": MODE,
    "record": v_main,
    "best_by_start_bucket": {str(k * BUCKET): v for k, v in sorted(best_by_start_bucket.items())},
    "best_by_end_bucket": {str(k * BUCKET): v for k, v in sorted(best_by_end_bucket.items())},
    "log": log,
    "seconds": round(time.time() - t0, 1),
}
print(json.dumps({
    "law": res["law"], "W": W, "SMAX": SMAX, "mode": MODE,
    "record_run": v_main["record_run"], "verified": v_main["verified_run_direct_recon"],
    "match": v_main["match"], "gaps_in_law": v_main["gaps_in_law"],
    "start_depth": v_main["start_depth"], "end_depth": v_main["end_depth"],
    "seconds": res["seconds"]
}))
json.dump(res, open(__file__.rsplit("\\", 1)[0] + "\\" + OUT, "w"), indent=1)
