import sys, json, time, threading
sys.setrecursionlimit(10_000_000)
threading.stack_size(64 * 1024 * 1024)
from survivor_sat import max_survival, selftest


def main():
    if not selftest():
        sys.exit("selftest failed")
    Dmin, Dmax, Nmin, Nmax, Smax = map(int, sys.argv[1:6])
    res = {}
    t0 = time.time()
    for delta in range(Dmin, Dmax + 1):
        row = {}
        for n in range(Nmin, Nmax + 1):
            row[n] = max_survival(delta, n, Smax)
        best = max(row.values())
        arg = [n for n, v in row.items() if v == best][:6]
        res[delta] = dict(best=best, argmax_n=arg, per_n=row)
        print(f"Delta={delta:3d} max_survival_stage={best:3d} n_at_max={arg}  [{time.time()-t0:.0f}s]", flush=True)
    json.dump(res, open(f"sweep_D{Dmin}-{Dmax}_n{Nmin}-{Nmax}_S{Smax}.json", "w"))


t = threading.Thread(target=main)
t.start()
t.join()
