#!/usr/bin/env python3
"""Export deepest-survivor carriers (SAT models) for the Wolfram verification notebook."""
import json, sys, threading
import generalp as G
import killer as K

sys.setrecursionlimit(1000000)
CFGS = [([1, 0], "odd", 5, 7), ([1, 0], "odd", 5, 3), ([1, 0], "odd", 8, 4), ([1, 0], "odd", 10, 3),
        ([1, 0], "odd", 10, 111),
        ([0, 0, 1], "dense", 8, 6), ([0, 0, 0, 1], "dense", 10, 23), ([0, 0, 1, 0, 0], "dense", 10, 14),
        ([1, 0, 1, 0, 1, 0, 1], "dense", 5, 21), ([0, 0, 0, 0, 1, 0, 0, 0], "dense", 8, 8),
        ([1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0], "dense", 10, 12)]
out = []


def run():
    for col0, mode, delta, n in CFGS:
        S = G.max_survival(col0, n, delta, 24, mode)
        b = 1 << (2 * n + 1) if S == 0 else K.best_carrier(col0, n, delta, S, mode)
        M = 2 * n + delta
        L = M + 2 * (S + 3) + 4
        ones = [t for t in range(L + 4) if (b >> t) & 1]
        # python's own view of stage S and S+1 (for the Wolfram side to match)
        out.append(dict(col0=col0, mode=mode, delta=delta, n=n, S=S, L=L, ones=ones,
                        py_surv=G.survival(col0, n, delta, b, S + 2)))
        print(col0, mode, delta, n, "S*", S, flush=True)


threading.stack_size(128 * 1024 * 1024)
t = threading.Thread(target=run)
t.start()
t.join()
json.dump(out, open("wolfram_input.json", "w"))
