#!/usr/bin/env python3
"""
frontier_footprint.py -- how hard is phi_k to COMPUTE?  (measures that, and nothing else)

** WITHDRAWN CONCLUSION. ** An earlier version of this header inferred "unbounded footprint =>
no finite case split can prove the successor theorem".  That inference is FALSE and is retracted.
The footprint governs how hard the new output bit D is to COMPUTE.  It says nothing about how hard D
is to PROVE SAFE.  The safety proof is a 3-bit case split on (B,C,D,E), constant in prefix length.
The successor theorem IS provable: choose D := (not B) and C, giving BCD != 010 and CDE != 010 for
every E.  See SELECTION_RULE.md, select_output_v4.py (21/21 seeds survive 60 levels) and
FrontierSelection.lean (compiled, Lean 4.35.0).

WHY THIS IS THE RIGHT NEXT STEP
Q2 of nonterminal_closure.py showed there is NO fixed escape bit (bit 1 fails on `11`, bit 0 on `0`).
So `Nonterminal(p) ==> exists b, Nonterminal(p.b)` needs a case analysis on the frontier state.

The whole question is whether that frontier state is FINITE. There is a clean reason to think the
frontier is linearly tractable:

    r[k] = go(k, 1),  go(0,t)=0,  go(1,t)=d(t),  go(k,t) = go(k-1,t+1) XOR (go(k-1,t) OR go(k-2,t))

and d(k) enters r[k] EXACTLY ONCE, through the XOR chain go(k,1) -> go(k-1,2) -> ... -> go(1,k) = d(k),
while every OR term only sees indices strictly below k. So necessarily

    r[k] = d(k) XOR phi_k ,        phi_k a function of d(1..k-1) only.

Therefore, appending bit b at prefix length n sets

    r[2n]   = d(2n)   XOR phi_{2n}   = 1 XOR phi_{2n}      <-- INDEPENDENT of b
    r[2n+1] = d(2n+1) XOR phi_{2n+1} = b XOR phi_{2n+1}

and the only new 010 windows are
    T1 = (r[2n-2], r[2n-1], r[2n])                  independent of b
    T2 = (r[2n-1], r[2n], r[2n+1])                  = (r[2n-1], rho, b XOR psi)

So the successor question is a question about (rho, psi) and their next-level images. If phi_k has a
BOUNDED footprint in d, the successor theorem is a finite case check. If not, it is not.

This script measures the footprint of phi_k exactly, the same way the F_0 footprint was measured:
enumerate the relevant bits, flip each one, see which flips change phi_k.

  Q4  footprint of phi_k -- is it bounded?
  Q5  footprint of (rho, psi) jointly, i.e. of (r[2n], r[2n+1]) -- the actual frontier state
  Q6  does the successor theorem hold as a function of the frontier state alone?
"""

import itertools, time

def build(kmax):
    """go(k,t) table over symbolic-by-tuple evaluation is expensive; instead we evaluate per
    assignment. d(i) = 1 if i even else x[(i-1)//2]."""
    pass

def phi_table(kmax, nbits):
    """For each k <= kmax and each assignment x in {0,1}^nbits, compute phi_k = r[k] XOR d(k).
    Returns dict k -> dict assignment -> phi value. Only assignments that supply all needed bits."""
    out = {}
    for k in range(2, kmax + 1):
        out[k] = {}
    for x in itertools.product((0, 1), repeat=nbits):
        memo = {}
        def d(i):
            if i % 2 == 0:
                return 1
            j = (i - 1) // 2
            return x[j] if j < nbits else None
        def go(k, t):
            key = (k, t)
            if key in memo:
                return memo[key]
            if k == 0:
                v = 0
            elif k == 1:
                v = d(t)
            else:
                a = go(k - 1, t + 1); b = go(k - 1, t); c = go(k - 2, t)
                v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
            memo[key] = v
            return v
        for k in range(2, kmax + 1):
            r = go(k, 1)
            dk = d(k)
            if r is None or dk is None:
                continue
            out[k][x] = r ^ dk
    return out

KMAX = 22
NBITS = (KMAX) // 2 + 1
t0 = time.time()
tab = phi_table(KMAX, NBITS)
print(f"== Q4  footprint of phi_k = r[k] XOR d(k), k = 2..{KMAX} ==")
print("   (enumerated all %d assignments of x[0..%d])" % (2**NBITS, NBITS - 1))
print()
for k in range(2, KMAX + 1):
    sub = tab[k]
    if not sub:
        print(f"  k={k:2d}: no complete assignments (needs x[0..{(k-2)//2}])"); continue
    # which x[j] does phi_k depend on?
    deps = []
    for j in range(NBITS):
        changed = False
        seen = {}
        for x, v in sub.items():
            xf = x[:j] + (1 - x[j],) + x[j+1:]
            if xf not in sub:
                continue
            if sub[xf] != v:
                changed = True
                break
        if changed:
            deps.append(j)
    span = (max(deps) - min(deps) + 1) if deps else 0
    nearest = (max(deps) + 1) if deps else 0     # how many x-bits below k are needed
    print(f"  k={k:2d}: depends on x{deps}   |deps|={len(deps):2d}  "
          f"span={span:2d}  max index needed={nearest}")
print()
print(f"runtime {time.time()-t0:.1f}s")
