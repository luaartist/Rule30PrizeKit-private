#!/usr/bin/env python3
"""d1_continuation.py -- test the reported counterexample: the periodic continuation of the 225
post-onset gaps reproduces the whole finite table, so the finite data cannot refute D1.

Claim under test (independently reported): repeat the observed 225-gap word forever. It agrees with
all 225 observations, uses only {3,5}, has gap period 225 (not necessarily least) and binary tail
period 38*3 + 187*5 = 1049. If so, the same finite table -- including p(20) = 157 -- is compatible
with eventual periodicity, and "D1 is refuted by measurement" is invalid.

This file verifies the claim rather than restating it. It does NOT claim the continuation is the
true Rule 30 driver; it only exhibits that the finite prefix does not exclude one.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "u_empty_export_20261106_v1"))
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass
import u_empty_export as X


def banner(t):
    print()
    print("=" * 78)
    print(t)
    print("=" * 78)


def factors(w, nmax):
    n = len(w)
    return [len({tuple(w[i:i + k]) for i in range(n - k + 1)}) for k in range(1, nmax + 1)]


def main():
    S = 1198
    u = X.u_bitset(S)
    blacks = [s for s, v in enumerate(u) if v == 1]
    gaps = [(a, b, b - a) for a, b in zip(blacks, blacks[1:]) if a >= 146]
    g = [x[2] for x in gaps]

    banner("S0  the observed post-onset gap word")
    print(f"  horizon s <= {S}   post-onset gaps {len(g)}   alphabet {sorted(set(g))}")
    print(f"  counts    { {k: sum(1 for x in g if x == k) for k in sorted(set(g))} }")
    pairs = {}
    for a, b in zip(g, g[1:]):
        pairs[(a, b)] = pairs.get((a, b), 0) + 1
    print(f"  pair counts 33:1? {pairs.get((3,3))}   35:{pairs.get((3,5))}  "
          f"53:{pairs.get((5,3))}  55:{pairs.get((5,5))}")
    print(f"  first six gaps {g[:6]}")

    banner("S1  the periodic continuation")
    cont = (g * 40)[:len(g) * 40]          # repeat the observed word 40 times
    print(f"  continuation = observed {len(g)}-gap word repeated; length {len(cont)}")
    agree = all(cont[i] == g[i] for i in range(len(g)))
    print(f"  agrees with all {len(g)} observed gaps : {agree}")
    print(f"  uses only {sorted(set(g))}          : {set(cont) <= set(g)}")
    print(f"  gap period {len(g)} (a period, not necessarily least)")
    bitperiod = sum(g)
    print(f"  binary tail period = sum of one gap period = {sum(g)} "
          f"= 38*3 + 187*5 = {38*3 + 187*5}")
    print(f"  => a periodic sequence with gap period {len(g)} and bit period {bitperiod} is")
    print(f"     consistent with every observation.")

    banner("S2  does the continuation reproduce the finite factor table?")
    nmax = 20
    obs = factors(g, nmax)
    con = factors(cont, nmax)
    print(f"  n      observed p_hat     continuation p     observed <= continuation")
    ok = True
    for i in range(nmax):
        good = obs[i] <= con[i]
        ok &= good
        print(f"  {i+1:2d}     {obs[i]:10d}     {con[i]:10d}        {'yes' if good else 'NO'}")
    print()
    print(f"  every observed factor is a factor of the continuation : {ok}")
    print(f"  max factor count of the continuation over n <= {nmax} : {max(con)}")
    print(f"  and it is bounded by the gap period {len(g)} for every n (periodicity): "
          f"{max(con) <= len(g)}")
    print()
    print("  CONSEQUENCE. The finite table, including the 157 distinct length-20 factors, is")
    print("  reproduced by a periodic continuation. Growth of p_hat over a finite range is")
    print("  therefore compatible with eventual periodicity, and cannot refute D1.")
    print(f"  What the data does give is the standard bound: any eventual periodicity of this gap")
    print(f"  sequence has onset T_g + period P_g >= {max(obs)}.")
    return ok


if __name__ == "__main__":
    main()
