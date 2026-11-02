#!/usr/bin/env python3
"""Incremental Branch C sweep with Lean-faithful localization k0 < M//2 (floor), k0 even >= 4.
Writes one JSON line per finished (M,k0) to branchc_sweep.jsonl so a stuck job never loses results.
usage: python branchc_sweep.py Mlo Mhi Smax"""
import sys, json, os, time
from multiprocessing import Pool
import branchc


def job(a):
    M, k0, Smax = a
    t = time.time()
    s = branchc.max_survival(M, k0, Smax)
    return dict(M=M, k0=k0, S=s, capped=(s == Smax), sec=round(time.time() - t, 2))


if __name__ == "__main__":
    Mlo, Mhi, Smax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    done = set()
    if os.path.exists("branchc_sweep.jsonl"):
        for l in open("branchc_sweep.jsonl"):
            d = json.loads(l)
            done.add((d["M"], d["k0"]))
    jobs = [(M, k0, Smax) for M in range(Mlo, Mhi + 1) for k0 in range(4, M // 2, 2)
            if (M, k0) not in done and k0 < M // 2]
    print("jobs", len(jobs), flush=True)
    with Pool(8) as p, open("branchc_sweep.jsonl", "a") as f:
        for r in p.imap_unordered(job, jobs, chunksize=1):
            f.write(json.dumps(r) + "\n")
            f.flush()
