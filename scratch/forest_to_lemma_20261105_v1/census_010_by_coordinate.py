#!/usr/bin/env python3
"""
census_010_by_coordinate.py -- WHERE does 010 actually live in recon aPsi?

The target is stated as "eventual avoidance of row-1 010". That phrase is ambiguous between
two different objects, and they behave differently:

  DEPTH k=1   : recon a 1 t = a t          (the driver itself, read across time)
  TIME  t=1   : recon a k 1  for k = 0,1,2,...  (the first reconstructed row, read across depth)

`recon` (Rule30ZeroBoundary.lean:507):
    recon a 0 t = false
    recon a 1 t = a t
    recon a (k+2) t = xor (recon a (k+1) (t+1)) ( recon a (k+1) t || recon a k t )
so the recursion DECREASES k. (A first version of this script recursed on k+1 and blew up.)

aPsi = NOT(centre t AND centre t+1)  -- the effective driver used by cell_eq_L_effective.
"""

import collections, sys

N = 400
off = N
row = 1 << off
centre = []
for _ in range(N):
    centre.append((row >> off) & 1)
    row = (row << 1) ^ (row | (row >> 1))

aPsi = [0 if (centre[t] == 1 and centre[t + 1] == 1) else 1 for t in range(N - 1)]
print(f"centre column      : {N} bits")
print(f"aPsi               : {len(aPsi)} bits = NOT(centre t AND centre t+1)")

memo = {}
def recon(k, t):
    key = (k, t)
    if key in memo:
        return memo[key]
    if k == 0:
        v = 0
    elif k == 1:
        v = aPsi[t]
    else:
        v = recon(k - 1, t + 1) ^ (1 if (recon(k - 1, t) or recon(k - 2, t)) else 0)
    memo[key] = v
    return v

print(f"recon a 1 t == aPsi t : {all(recon(1, t) == aPsi[t] for t in range(30))}")
print()

def census(vals):
    pos = [j for j in range(len(vals) - 2)
           if vals[j] == 0 and vals[j + 1] == 1 and vals[j + 2] == 0]
    return len(pos), pos

print("== 010 count by DEPTH k (fixed depth, across time) ==")
for k in range(1, 13):
    vals = [recon(k, t) for t in range(150)]
    n, pos = census(vals)
    print(f"  depth {k:2d}: 010 count {n:4d}   first 44: {''.join(map(str, vals[:44]))}")

print()
print("== 010 count by TIME t (fixed time, across depth) ==")
for t in range(0, 8):
    vals = [recon(k, t) for k in range(0, 150)]
    n, pos = census(vals)
    print(f"  time  {t:2d}: 010 count {n:4d}   first 44: {''.join(map(str, vals[:44]))}")

print()
print("== 3-gram census ==")
print("  aPsi itself (depth 1):",
      dict(collections.Counter(tuple(aPsi[K:K + 3]) for K in range(len(aPsi) - 2))))
r1 = [recon(k, 1) for k in range(0, 200)]
print("  time-1 row          :",
      dict(collections.Counter(tuple(r1[K:K + 3]) for K in range(len(r1) - 2))))