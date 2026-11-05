#!/usr/bin/env python3
"""
quotient_test.py -- the tree IS the transition system. Test the quotient.

MY ERROR, STATED FIRST
I wrote "a Markov chain needs fixed transitions; we don't have them" and "König cannot apply
because the state is an unbounded prefix". Both were compartmentalisation errors:

  * The transition in `T_W` IS fixed: node -> node.b, two children, prefix-closed. Prefix
    closure IS the Markov property -- the future of a node depends only on the node. So `T_W`
    is a Markov-style transition system already, in tree coordinates.
  * König needs finite BRANCHING (2, satisfied) and infinitely many nodes. It does not need
    a finite state space. So König does apply to `T_W`.
  * What actually blocks the transfer to the survivor is different and simpler: `T_W` is over
    the RIGIDITY-ONLY class (arbitrary x), while the target is about the single sequence
    v = u empty. That is a scope objection, not a finite-state objection.

THE REAL QUESTION THE STATE SPACE SUGGESTS
The state is the whole prefix -- unbounded. But what does a node have to CARRY to determine
its legal extensions? If distinct prefixes become equivalent in that sense, the quotient is
small, and pigeonhole applies to the quotient. This is the "information carried by the state"
question, and it is testable.

For a surviving prefix p at depth d define

    sig_h(p) = the vector (#surviving descendants at d+1, ..., d+h)

Two prefixes with the same sig_h are indistinguishable for h steps ahead. Measure how many
DISTINCT signatures occur among the survivors at each depth. Bounded count => finite quotient.

CAVEAT up front: a bounded signature count at fixed h is a quotient for h steps only. It is
not an invariant family and it is not a certificate. Stated again at the bottom.
"""

import time
from collections import Counter

def r_prefix(x, n, W=0):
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
            a = go(kk-1, tt+1); b = go(kk-1, tt); c = go(kk-2, tt)
            v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
        memo[key] = v
        return v
    return [go(k, 1) for k in range(0, 2*n)]

def survives(x, W=0):
    r = r_prefix(x, len(x), W)
    for K in range(W, len(r) - 3):
        if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0:
            return False
    return True

NMAX = 18
t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    frontier = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)))]
    levels[n] = frontier
    if not frontier:
        print("died at", n); break

print(f"== T_0 level sizes to n={NMAX} ==")
print("   " + "  ".join(f"{n}:{len(levels[n])}" for n in range(10, NMAX+1)))
print()

# --- one-step continuation signature -------------------------------------------
print("== one-step signature: { b : p.b survives } ==               <= finite quotient? ==")
for n in range(10, NMAX):
    sigs = Counter()
    for p in levels[n]:
        s = tuple(b for b in (0,1) if p + (b,) in set(levels[n+1]))
        sigs[s] += 1
    print(f"  depth {n:2d}: {len(sigs)} distinct signature(s) {dict(sigs)}")
print()

# --- h-step descendant-count vector ---------------------------------------------
print("== h-step signature: (#descendants at n+1, ..., n+h) ==        <= finite quotient? ==")
for h in (2, 3, 4):
    print(f"  h={h}:")
    for n in range(10, NMAX - h + 1):
        sigs = Counter()
        dsets = {}
        for m in range(n+1, n+h+1):
            dsets[m] = {q[:n] for q in levels[m]}
        for p in levels[n]:
            vec = tuple(len({q for q in levels[m] if q[:n] == p}) for m in range(n+1, n+h+1))
            sigs[vec] += 1
        print(f"    depth {n:2d}: {len(sigs):3d} distinct vectors over {len(levels[n]):3d} nodes")
print()
print(f"runtime {time.time()-t0:.1f}s")
print()
print("CAVEAT: a bounded signature count at fixed h is a quotient for h steps, not an")
print("invariant family and not a certificate. It measures how much information a node carries")
print("about the next h levels -- nothing more.")