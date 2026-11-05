#!/usr/bin/env python3
"""
adversarial_x.py -- the decisive test for whether `alt_even` ALONE gives recurrence.

Random x produced many 010 in r (12/12 trials). But that is not a theorem. The question
that decides the proof strategy is:

    does there EXIST x such that r(k) = recon d k 1 avoids 010 for all k beyond some W?

If yes  -> the alternating-even structure is insufficient, and recurrence must use a
           property of u empty specifically.
If no   -> `alt_even` alone forces recurrence, and the short proof is worth hunting.

Greedy construction: build x_s in order, and at each stage try both values, keeping the
branch that minimises the number of 010 occurrences in the newly determined prefix of r.
Since r(k) for small k depends only on low-index x, a greedy/local search is meaningful
for the earliest depths; it is a search heuristic, not a proof either way.
"""

import itertools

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

def make_d(x):
    d = []
    for v in x:
        d.append(1); d.append(v)
    return d

def r_of(x, maxk=None):
    d = make_d(x)
    if maxk is None:
        maxk = len(d) - 2          # recon d k 1 reads d at times 1..k, so k <= len(d)-2
    maxk = min(maxk, len(d) - 2)
    memo = {}
    return [recon(d, k, 1, memo) for k in range(maxk + 1)]

print("== exhaustive small search: is there ANY x of length n with no 010 in r ? ==")
print("   (r depths up to 2n, checking K < 2n-2)")
print()
for n in range(1, 15):
    best = None
    killers = []
    for bits in itertools.product((0, 1), repeat=n):
        x = list(bits)
        r = r_of(x)
        c = [K for K in range(len(r) - 3)
             if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0]
        if not c:
            killers.append(x)
        if best is None or len(c) < best[0]:
            best = (len(c), x)
    print(f"  n={n:2d}: x with ZERO 010 = {len(killers)}"
          + (f"   example {killers[0]}" if killers else "")
          + f"   |  best (fewest 010) = {best[0]} with x={best[1]}")

print()
print("== greedy adversarial construction, longer horizon ==")
N = 60
x = []
for s in range(N):
    cur_r = r_of(x + [0])
    def score(r):
        return sum(1 for K in range(len(r) - 3)
                   if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0)
    s0 = score(cur_r)
    cur_r1 = r_of(x + [1])
    s1 = score(cur_r1)
    x.append(0 if s0 <= s1 else 1)
r = r_of(x)
c = [K for K in range(len(r) - 3) if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0]
print(f"  greedy x (n={N}) 010 count = {len(c)}")
print(f"  greedy x = {''.join(map(str,x))}")
print(f"  its r    = {''.join(map(str,r[:60]))}")
print(f"  last 010 at K = {c[-1] if c else None}")
print()
print("Reading: a nonzero count means the greedy adversary could not kill 010,")
print("which is evidence (not proof) that alt_even alone may suffice.")
