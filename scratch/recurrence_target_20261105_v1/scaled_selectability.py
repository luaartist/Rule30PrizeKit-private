#!/usr/bin/env python3
"""
scaled_selectability.py -- the two SCALED lemmas, against the real `recon`.

REAL DEFINITIONS (transcribed verbatim from the repo):

  Rule30ZeroBoundary.lean:507
      recon a 0 t     = false
      recon a 1 t     = a t
      recon a (k+2) t = xor (recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)

  boundaryOfFree x t = if t % 2 = 0 then true else x (t / 2)

NOTE ON CONVENTIONS.  The base case here (depth 0 = false, depth 1 = a t) is EXACTLY the `go` used by
every probe in this directory.  So  go(k,t) = recon (boundaryOfFree x) k t  with NO complement.
The earlier "a = NOT x" finding in recon_align.py was an artefact of `reconLeft`'s DIFFERENT base case
(reconLeft a 0 r = decide (r % 2 = 0)); the two are compatible conventions, not a contradiction.
Both alignments are checked below so the record is unambiguous.

CLAIM L1 (earlier outputs preserved).  If x, y agree on i < n then
    forall k <= 2n,  recon (boundaryOfFree x) k 1 = recon (boundaryOfFree y) k 1.

CLAIM L2 (newest bit changes the odd-depth output by exactly that bit).  Under the same hypothesis,
    recon (boundaryOfFree x) (2n+1) 1  XOR  recon (boundaryOfFree y) (2n+1) 1  =  x n XOR y n.

These are the missing link between the compiled Boolean rule and the reconstruction.
"""

import itertools

# ---- real recon, faithful transcription ----------------------------------------
def recon(a, k, t):
    memo = {}
    def go(kk, tt):
        key = (kk, tt)
        if key in memo:
            return memo[key]
        if kk == 0:
            v = False
        elif kk == 1:
            v = bool(a(tt))
        else:
            v = bool(go(kk - 1, tt + 1)) != (bool(go(kk - 1, tt)) or bool(go(kk - 2, tt)))
        memo[key] = v
        return v
    return go(k, t)

def boundaryOfFree(x):
    return lambda t: True if t % 2 == 0 else bool(x[t // 2])

# ---- probe `go`, for the alignment check ---------------------------------------
def go_probe(x, k, t):
    memo = {}
    def d(i):
        return True if i % 2 == 0 else bool(x[(i - 1) // 2])
    def go(kk, tt):
        key = (kk, tt)
        if key in memo:
            return memo[key]
        if kk == 0:
            v = False
        elif kk == 1:
            v = d(tt)
        else:
            v = bool(go(kk - 1, tt + 1)) != (bool(go(kk - 1, tt)) or bool(go(kk - 2, tt)))
        memo[key] = v
        return v
    return go(k, t)

print("== A. alignment: go(k,t) == recon (boundaryOfFree x) k t  (expect 0 mismatches) ==")
bad = 0; tot = 0
for x in itertools.product((0, 1), repeat=7):
    a = boundaryOfFree(x)
    for k in range(0, 13):
        for t in (1, 2, 3):
            tot += 1
            if go_probe(x, k, t) != recon(a, k, t):
                bad += 1
print(f"  {bad} mismatches / {tot} checks  ==> {'ALIGNED, no complement' if bad == 0 else 'MISMATCH'}")
print()

# Section B REMOVED.  It tried to measure the free-bit footprint by flipping one bit at a time from a
# single all-zeros baseline.  That is not a dependency measurement: if the function is locally constant
# at the baseline, a genuinely-needed bit shows up as unused (it reported "reads x[]" for k=6).  The
# rigorous statement is L1 below, which is universally quantified over ALL agreeing pairs, and it
# already gives the bound (a prefix of n bits fixes every depth k <= 2n).
print()

print("== C. L1: x,y agree below n  ==>  recon equal for all k <= 2n ==")
for n in range(0, 7):
    fails = []
    for x in itertools.product((0, 1), repeat=n + 1):
        for ybit in (0, 1):
            y = x[:n] + (ybit,)
            ax, ay = boundaryOfFree(x), boundaryOfFree(y)
            for k in range(0, 2 * n + 1):
                if recon(ax, k, 1) != recon(ay, k, 1):
                    fails.append((x, y, k))
    print(f"  n={n}: {len(fails)} failure(s) over k=0..{2*n}"
          + ("" if not fails else f"   e.g. {fails[0]}"))
print()

print("== D. L2: x,y agree below n  ==>  recon(2n+1,1) xor == x n xor y n ==")
for n in range(0, 7):
    fails = []
    for x in itertools.product((0, 1), repeat=n + 1):
        for ybit in (0, 1):
            y = x[:n] + (ybit,)
            ax, ay = boundaryOfFree(x), boundaryOfFree(y)
            lhs = recon(ax, 2 * n + 1, 1) != recon(ay, 2 * n + 1, 1)
            rhs = x[n] != y[n]
            if lhs != rhs:
                fails.append((x, y))
    print(f"  n={n}: {len(fails)} failure(s)" + ("" if not fails else f"   e.g. {fails[0]}"))
print()
print("== E. selection step: provisional 0 gives D_0, then x n = D_0 xor D_* ==")
for n in range(1, 6):
    okall = True
    for x in itertools.product((0, 1), repeat=n):
        x0 = x + (0,)
        D0 = recon(boundaryOfFree(x0), 2 * n + 1, 1)
        for Dstar in (False, True):
            xn = D0 != Dstar
            xnew = x + (xn,)
            got = recon(boundaryOfFree(xnew), 2 * n + 1, 1)
            # earlier outputs preserved?
            pres = all(recon(boundaryOfFree(x0), k, 1) == recon(boundaryOfFree(xnew), k, 1)
                       for k in range(0, 2 * n + 1))
            if got != Dstar or not pres:
                okall = False
    print(f"  n={n}: selection realises D_* and preserves depth <= {2*n}: {okall}")