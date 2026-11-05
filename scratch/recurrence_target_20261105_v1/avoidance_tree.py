#!/usr/bin/env python3
"""
avoidance_tree.py -- the prefix-closed avoidance tree for the RIGIDITY-ONLY class.

Corrects the previous claim. The earlier exhaustive run showed only that some finite prefixes
have no 010 within a FINITE depth window. That is a DELAY, not a demonstration that rigidity is
insufficient for eventual recurrence. The two are different statements and this script tests the
second one properly.

SETUP (rigidity-only class)
    d(2s) = 1,  d(2s+1) = x_s       (this is exactly the proved `alt_even` structure)
    r(k)  = recon d k 1
    Occurs010 at K   <=>  (r(K+1), r(K+2), r(K+3)) = (0,1,0)

DETERMINACY
    r(k) reads d at times 1..k. The odd times 1,3,..,2s+1 need x_0..x_s.
    So with n free bits x_0..x_{n-1}, r(k) is determined for k <= 2n-1.
    `Occurs010 K` needs r(K+3), so it is checkable iff K <= 2n-4.

THE TREE, for a fixed cutoff W
    T_W = { p : a prefix of length n whose DETERMINED cells contain no Occurs010 at any
            offset K with W <= K <= 2n-4 }.

Prefix-closed: a prefix of p has a subset of p's determined cells, so it also avoids.
Finitely branching (2 children). By Koenig, T_W infinite => an infinite boundary avoiding
Occurs010 at every offset >= W. T_W finite => every infinite boundary produces an occurrence
at some offset >= W.

Both outcomes are informative. Reaching a depth cap is NEITHER: it is "no termination found
in the searched range" and is reported as such.
"""

import sys

def recon_d(k, t, x):
    """recon d k t with d(2s)=1, d(2s+1)=x[s]; iterative memo keyed on (k,t)."""
    # d(t) lookup
    def d(idx):
        if idx % 2 == 0:
            return 1
        s = (idx - 1) // 2
        return x[s] if s < len(x) else None
    memo = {}
    def go(kk, tt):
        key = (kk, tt)
        if key in memo:
            return memo[key]
        if kk == 0:
            v = 0
        elif kk == 1:
            v = d(tt)
        else:
            a = go(kk - 1, tt + 1)
            b = go(kk - 1, tt)
            c = go(kk - 2, tt)
            if a is None or b is None or c is None:
                v = None
            else:
                v = a ^ (1 if (b or c) else 0)
        memo[key] = v
        return v
    return go(k, t)


def r_prefix(x, n):
    """r(k) for k = 0..2n-1 using ONE memo over (k,t). None where undetermined."""
    memo = {}

    def d(idx):
        if idx % 2 == 0:
            return 1
        s = (idx - 1) // 2
        return x[s] if s < len(x) else None

    def go(kk, tt):
        key = (kk, tt)
        if key in memo:
            return memo[key]
        if kk == 0:
            v = 0
        elif kk == 1:
            v = d(tt)
        else:
            a = go(kk - 1, tt + 1)
            b = go(kk - 1, tt)
            c = go(kk - 2, tt)
            v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
        memo[key] = v
        return v

    return [go(k, 1) for k in range(0, 2 * n)]


def occ(r, K):
    if K + 3 >= len(r):
        return None
    a, b, c = r[K + 1], r[K + 2], r[K + 3]
    if a is None or b is None or c is None:
        return None
    return (a == 0 and b == 1 and c == 0)


def survives(x, W):
    """True if the prefix avoids Occurs010 at every DETERMINED offset K >= W."""
    r = r_prefix(x, len(x))
    for K in range(W, len(r) - 3):
        v = occ(r, K)
        if v is True:
            return False
    return True


def tree_size(W, n_max):
    """BFS over surviving prefixes; returns per-depth counts."""
    counts = {0: 1}
    frontier = [()]
    for n in range(1, n_max + 1):
        nxt = []
        for p in frontier:
            for bit in (0, 1):
                q = p + (bit,)
                if survives(list(q), W):
                    nxt.append(q)
        counts[n] = len(nxt)
        frontier = nxt
        if not frontier:
            return counts, n
    return counts, None


print("== parity audit of the constant-x examples (correcting my previous report) ==")
for name, xv in (("x = 0", 0), ("x = 1", 1)):
    x = [xv] * 12
    r = r_prefix(x, 12)
    holds = [K for K in range(len(r) - 3) if occ(r, K) is True]
    print(f"  {name}: r = {''.join(str(v) for v in r[:14])}   "
          f"Occurs010 at K in {holds[:8]} ...  parity = "
          f"{'even' if all(k % 2 == 0 for k in holds) else ('odd' if all(k % 2 == 1 for k in holds) else 'mixed')}")
print("  (previous report said x=0 gives odd K -- that was wrong; it is EVEN, including K=0)")
print()

print("== avoidance tree T_W: does it die? ==")
NMAX = 13
for W in range(0, 7):
    counts, died = tree_size(W, NMAX)
    seq = [counts.get(n, 0) for n in range(0, min(NMAX, 8) + 1)]
    if died is not None:
        print(f"  W={W}: TREE DIED at depth {died}   counts n=0..{min(died,8)}: {seq}")
    else:
        print(f"  W={W}: survived to n={NMAX}   counts n=0..8: {seq}"
              f"   at n={NMAX}: {counts[NMAX]}")
print()
print(f"  depth cap used: n_max = {NMAX}")
print("  A tree that DIES proves every infinite boundary has an occurrence beyond W.")
print("  Survival to the cap is NOT a proof of an infinite avoiding boundary.")
