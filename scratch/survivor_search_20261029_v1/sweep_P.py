#!/usr/bin/env python3
"""Step 1: survival depth (max stage, S<=SMAX) over period P, col0 pattern, Delta, n.
SAT-exact (CaDiCaL).  Output: sweep_P_results.json"""
import sys, json, time, random, threading, itertools
from multiprocessing import Pool
import generalp as G

SMAX = 16
DELTAS = (5, 8, 10)
NS = list(range(2, 26))


def col0_samples(P, rnd, k=10):
    pats = set()
    if P <= 4:
        for v in range(1, 2 ** P):
            pats.add(tuple((v >> i) & 1 for i in range(P)))
    else:
        alt = tuple(1 if i % 2 == 0 else 0 for i in range(P))
        pats.add(alt)
        while len(pats) < k:
            v = rnd.randrange(1, 2 ** P)
            pats.add(tuple((v >> i) & 1 for i in range(P)))
    # drop non-primitive (true period < P) except keep nothing
    out = []
    for p in sorted(pats):
        prim = all(p != p[s:] + p[:s] for s in range(1, P) if P % s == 0 or True)
        if prim:
            out.append(list(p))
    return out


def work(args):
    col0, mode, delta, n = args
    sys.setrecursionlimit(1000000)
    res = {}

    def run():
        res["s"] = G.max_survival(col0, n, delta, SMAX, mode)

    threading.stack_size(64 * 1024 * 1024)
    t = threading.Thread(target=run)
    t.start()
    t.join()
    return (col0, mode, delta, n, res["s"])


if __name__ == "__main__":
    rnd = random.Random(7)
    jobs = [([1, 0], "odd", d, n) for d in DELTAS for n in NS]  # period-2 reference
    for P in range(2, 17):
        for c in col0_samples(P, rnd):
            for d in DELTAS:
                for n in NS:
                    jobs.append((c, "dense", d, n))
    print("jobs", len(jobs), flush=True)
    t0 = time.time()
    out = []
    with Pool(8) as pool:
        for i, r in enumerate(pool.imap_unordered(work, jobs, chunksize=8)):
            out.append(r)
            if i % 2000 == 0:
                print(i, round(time.time() - t0), flush=True)
    json.dump(out, open("sweep_P_results.json", "w"))
    print("done", round(time.time() - t0), "s")
