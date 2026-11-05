#!/usr/bin/env python3
"""
driver_structure.py -- what does the ALREADY-PROVED structure of d force?

From the repository (Rule30ZeroBoundary.lean:628, and Rule30PeriodTwoSideways.lean:69-72):

    alt f t      = if t % 2 = 0 then true else f (t / 2)
    alt_even f s : alt f (2*s)   = true          <-- PROVED, for EVERY f
    alt_odd  f s : alt f (2*s+1) = f s

    d t = zrow (Psi empty) t 1 = alt (fun s => ! u empty s) t        (Theta_col / Psi_col)

therefore

    d (2*s) = true           for EVERY s, PROVED and independent of the right half
    d (2*s+1) = ! u empty s  for every s

So d is rigid at even indices: d = 1, x0, 1, x1, 1, x2, ... with the 1s not a hypothesis.

The question this script answers, before any proof attempt:

    Does the alternating-even structure ALONE force unbounded 010 in r(k) = recon d k 1?

If YES, recurrence follows from `alt_even` alone and no property of u empty is needed.
If NO, the argument needs real input about u empty and the structure is only a constraint.
"""

import random, sys

def recon(d, k, t, memo):
    key = (k, t)
    if key in memo:
        return memo[key]
    if k == 0:
        v = 0
    elif k == 1:
        v = d[t]
    else:
        v = recon(d, k - 1, t + 1, memo) ^ (1 if (recon(d, k - 1, t, memo)
                                                  or recon(d, k - 2, t, memo)) else 0)
    memo[key] = v
    return v


def row1(d, maxk):
    """r(k) = recon d k 1 for k = 0..maxk"""
    memo = {}
    return [recon(d, k, 1, memo) for k in range(maxk + 1)]


def occ010(r, K):
    """Occurs010 shape: depths K+1, K+2, K+3 at time 1."""
    return r[K + 1] == 0 and r[K + 2] == 1 and r[K + 3] == 0


def census(r):
    return [K for K in range(len(r) - 3) if occ010(r, K)]


def make_d(x):
    """d(2s) = true, d(2s+1) = x[s]  -- exactly the alt structure."""
    d = []
    for s in range(len(x)):
        d.append(1)
        d.append(x[s])
    return d


MAXK = 400

print("== 1. arbitrary x: does alternating-even structure alone give 010 in r ? ==")
print()
random.seed(20261105)
tot = 0
no_occ = 0
counts = []
for trial in range(12):
    x = [random.getrandbits(1) for _ in range(MAXK)]
    d = make_d(x)
    r = row1(d, MAXK)
    c = census(r)
    counts.append(len(c))
    tot += len(c)
    if not c:
        no_occ += 1
    print(f"  random x trial {trial:2d}: 010 count in r = {len(c):4d}   "
          f"first at K = {c[0] if c else None}")
print()
print(f"  trials with ANY 010: {12-no_occ}/12      total 010 occurrences: {tot}")
print()

print("== 2. structured x cases ==")
print()
cases = {
    "x all 1 (d = 1,1,1,1,...)": [1] * MAXK,
    "x all 0 (d = 1,0,1,0,...)": [0] * MAXK,
    "x = 101010...":             [1 if i % 2 == 0 else 0 for i in range(MAXK)],
    "x = 010101...":             [0 if i % 2 == 0 else 1 for i in range(MAXK)],
}
for name, x in cases.items():
    d = make_d(x)
    r = row1(d, MAXK)
    c = census(r)
    print(f"  {name:28s}: d[0:12]={''.join(map(str,d[:12]))}  r[1:13]={''.join(map(str,r[1:13]))}  "
          f"010 count={len(c)}")
print()

print("== 3. is r itself eventually periodic for random x ? ==")
random.seed(7)
for trial in range(4):
    x = [random.getrandbits(1) for _ in range(MAXK)]
    d = make_d(x)
    r = row1(d, MAXK)
    seen, rep = {}, None
    for i, v in enumerate(r):
        key = tuple(r[max(0, i - 30):i + 1])
        if key in seen:
            rep = (seen[key], i - seen[key]); break
        seen[key] = i
    print(f"  trial {trial}: window-31 repeat = {rep}")
print()
print("NOTE: alternating-even structure is PROVED in the repo (`alt_even`).")
print("Whether it forces 010 is what the counts above measure, not prove.")