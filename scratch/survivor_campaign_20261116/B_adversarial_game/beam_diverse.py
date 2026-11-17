"""Full-history adversary with diversity-preserving beam (prevents doomed-run beam collapse).

Keeps W//2 top-run states, W//4 stratified across run quantiles (protecting fresh starts),
and W//4 uniform random states. Re-verifies the record by direct packed recon.

usage: python beam_diverse.py LAW W SMAX SEED OUT
"""
import json
import random
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lib import *


def hist_blacks(h):
    out = []
    while h is not None:
        h, s = h
        out.append(s)
    return out[::-1]


def main():
    LAW, W, SMAX, SEED, OUT = sys.argv[1:6]
    W, SMAX, SEED = int(W), int(SMAX), int(SEED)
    law = law_gapset(tuple(int(c) for c in LAW[1:])) if LAW[0] == "g" else (law_ge2whites() if LAW == "ge2" else law_free())
    rng = random.Random(SEED)
    u = load_u()
    S0 = 147
    assert u[146] == 1
    st, rows = state_from_v(u[:S0])
    last010 = max(k + 3 for k in occ010(rows))
    # beam entry: (st, lb, run, hist, start_depth)
    beam = [(st, 146, st.n - 1 - last010, None, last010 + 1)]
    best_by_bucket = {}
    record = (0, None, None)
    t0 = time.time()
    BUCKET = 1000
    log = []

    w_top = W // 2
    w_strat = W // 4
    w_rand = W - w_top - w_strat

    for s in range(S0, SMAX):
        nxt = []
        for (cst, lb, run, hist, rstart) in beam:
            for vb in law(s - lb):
                nst, out = push_v_free(cst, vb)
                a2, a1 = cst.r2
                seq = [a2, a1] + out
                r = run + 2
                ns = rstart
                d0 = cst.n
                if seq[0] == 0 and seq[1] == 1 and seq[2] == 0:
                    r = 1
                    ns = d0 + 1
                if seq[1] == 0 and seq[2] == 1 and seq[3] == 0:
                    r = 0
                    ns = d0 + 2
                nh = (hist, s) if vb else hist
                nxt.append((nst, s if vb else lb, r, nh, ns))

        rng.shuffle(nxt)
        nxt.sort(key=lambda x: -x[2])
        if len(nxt) <= W:
            beam = nxt
        else:
            top_part = nxt[:w_top]
            rest = nxt[w_top:]
            # Stratified picks evenly spaced across rest (sorted by run)
            step = len(rest) / max(w_strat, 1)
            strat_idx = set()
            strat_part = []
            for i in range(w_strat):
                idx = min(int(i * step), len(rest) - 1)
                if idx not in strat_idx:
                    strat_idx.add(idx)
                    strat_part.append(rest[idx])
            rem_pool = [rest[i] for i in range(len(rest)) if i not in strat_idx]
            rand_part = rng.sample(rem_pool, min(W - len(top_part) - len(strat_part), len(rem_pool)))
            beam = top_part + strat_part + rand_part

        top = beam[0]
        depth = 2 * s + 1
        bk = depth // BUCKET
        if top[2] > best_by_bucket.get(bk, (-1,))[0]:
            best_by_bucket[bk] = (top[2], depth)
        if top[2] > record[0]:
            record = (top[2], depth, top[3])
        if s % 500 == 0:
            n_origins = len({x[4] for x in beam})
            log.append({
                "s": s, "depth": depth, "top_run": top[2], "record": record[0],
                "distinct_origins": n_origins, "t": round(time.time() - t0, 1)
            })
            print(log[-1], flush=True)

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
    res = {
        "mode": "diverse_beam",
        "law": law.name, "W": W, "SMAX": SMAX, "seed": SEED,
        "record_run": rec_run, "record_end_depth": rec_end, "record_start_depth": rec_end - rec_run + 1,
        "verified_run_direct_recon": verified_run, "gaps_in_law": law_ok,
        "record_gap_word_tail": gaps[-80:],
        "best_by_bucket": {str(k * BUCKET): v_ for k, v_ in sorted(best_by_bucket.items())},
        "log": log, "seconds": round(time.time() - t0, 1),
    }
    print(json.dumps({k: res[k] for k in ("record_run", "record_end_depth", "verified_run_direct_recon", "gaps_in_law", "best_by_bucket")}))
    Path(__file__).resolve().parent.joinpath(OUT).write_text(json.dumps(res, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
