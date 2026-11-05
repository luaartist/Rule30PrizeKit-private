#!/usr/bin/env python3
"""
column_form.py -- the target is the ODD-TIME column at s = 0. Find its general form.

KEY REALISATION
    Occurs010 at K  means  (R_{K+1}(1), R_{K+2}(1), R_{K+3}(1)) = (0,1,0)
    and time 1 = 2*0 + 1, so the whole target lives in the odd-time column at s = 0,
    with DEPTH varying. So define

        F_s(k) := recon d k (2s+1),     d(2j) = 1, d(2j+1) = !v_j

    and the target is: for every W there is K >= W with
    (F_0(K+1), F_0(K+2), F_0(K+3)) = (0,1,0).

This script computes F_s(k) as an exact Boolean function of v_s, v_{s+1}, ... and reports
(a) which v indices each depth depends on, and (b) the function itself in a readable form.
That is the general form the fixed-depth table (depths 1-4) was a prefix of.
"""

import itertools

N = 12          # number of v bits
KMAX = 22       # depths to compute

def recon_table(k, s):
    """truth table of F_s(k) over all 2^N assignments of v_0..v_{N-1}"""
    out = []
    for mask in range(1 << N):
        v = [(mask >> i) & 1 for i in range(N)]
        # d is indexed by time; get(t) with t up to 2N
        def get(t):
            if t > 2 * N:          # beyond supplied data: treat as 0 (flagged below)
                return 0
            if t % 2 == 0:
                return 1
            j = (t - 1) // 2
            return 1 - v[j]        # d(2j+1) = !v_j
        memo = {}
        def R(kk, tt):
            key = (kk, tt)
            if key in memo:
                return memo[key]
            if kk == 0:
                val = 0
            elif kk == 1:
                val = get(tt)
            else:
                val = R(kk-1, tt+1) ^ (1 if (R(kk-1, tt) or R(kk-2, tt)) else 0)
            memo[key] = val
            return val
        out.append(R(k, 2*s + 1))
    return out

print("== F_0(k) = recon d k 1 : dependency footprint and function ==")
print(f"   (N = {N} v-bits, {1<<N} assignments per depth)")
print()
prev_dep = 0
for k in range(0, KMAX + 1):
    fresh = recon_table(k, 0)
    # which v indices matter?  test by flipping each
    dep = []
    for j in range(N):
        bit = 1 << j
        if any(fresh[m] != fresh[m ^ bit] for m in range(1 << N)):
            dep.append(j)
    # express as a short signature: value on the pattern where v_dep are all 0 except one
    n_ones = sum(fresh)
    print(f"  k={k:2d}: depends on v{dep}   ones={n_ones:5d}/{1<<N}   "
          f"const? {len(dep)==0}")
print()
print("== spot check of the depths 1-4 table from the script ==")
names = {1: "!(v0)", 2: "v0", 3: "!(v1)", 4: "v0 && v1"}
for k in (1, 2, 3, 4):
    t = recon_table(k, 0)
    ok = True
    for mask in range(1 << N):
        v0 = mask & 1
        v1 = (mask >> 1) & 1
        want = {1: 1 - v0, 2: v0, 3: 1 - v1, 4: v0 & v1}[k]
        if t[mask] != want:
            ok = False
            break
    print(f"  k={k}: matches '{names[k]}' on all {1<<N} assignments? {ok}")