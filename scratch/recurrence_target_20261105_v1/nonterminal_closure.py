#!/usr/bin/env python3
"""
nonterminal_closure.py -- the weaker law c>0 => g>0, and WHICH bit extends.

The target from review:

    c(p) > 0  ==>  g(p) > 0          (c = #surviving children, g = #surviving grandchildren)

If universal, S = {p : c(p) > 0} satisfies p in S ==> exists b, p.b in S, giving an infinite
boundary in the rigidity-only class by choice. So the proof obligation is a SUCCESSOR theorem:

    Nonterminal(p) ==> exists b, Nonterminal(p.b)

This script asks three questions:
  Q1  does c>0 => g>0 hold at every depth 8..20 (not just in the census to n=14)?
  Q2  is there a FIXED escape bit, i.e. is p.1 always surviving when p survives?  p.0?
  Q3  if not fixed, what is the minimal lookahead that always finds an escape?

Q2 matters most: a fixed escape bit is a one-line proof; a varying one still gives closure but
needs a case analysis.
"""

import time
from itertools import product

def r_prefix(x, upto=None):
    """r[k] for k <= upto (default 2*len(x)-1). reconstruction column at time 1."""
    n = len(x)
    if upto is None:
        upto = 2 * n - 1
    memo = {}
    def d(i):
        return 1 if i % 2 == 0 else (x[(i - 1) // 2] if (i - 1) // 2 < n else None)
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
    return [go(k, 1) for k in range(0, upto + 1)]

def survives(x, W=0):
    r = r_prefix(x)
    for K in range(W, len(r) - 3):
        if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0:
            return False
    return True

NMAX = 20
t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    frontier = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)))]
    levels[n] = frontier
    if not frontier:
        print("TREE DIED at depth", n); break

print(f"== level sizes to n={NMAX} ==")
print("   " + "  ".join(f"{n}:{len(levels[n])}" for n in range(10, min(NMAX, len(levels)-1)+1)))
print()

# ---- Q1: c > 0 ==> g > 0 -------------------------------------------------------
print("== Q1  c>0 ==> g>0  at every depth ==")
q1_fail = []
for n in range(8, NMAX - 1):
    nxt = set(levels[n + 1]); nxt2 = set(levels[n + 2])
    bad = []
    for p in levels[n]:
        c = sum(1 for b in (0, 1) if p + (b,) in nxt)
        g = sum(1 for b, c2 in product((0, 1), repeat=2) if p + (b, c2) in nxt2)
        if c > 0 and g == 0:
            bad.append((p, c, g))
    print(f"  depth {n:2d}: {'OK' if not bad else f'{len(bad)} VIOLATION(S)'}"
          f"   (nodes {len(levels[n])})" + ("" if not bad else f"  e.g. {bad[0]}"))
    if bad:
        q1_fail.append(n)
print(f"  ==> c>0 => g>0 : {'HOLDS at every depth 8..' + str(NMAX-2) if not q1_fail else 'FAILS'}")
print()

# ---- Q2: fixed escape bit ------------------------------------------------------
print("== Q2  is there a FIXED escape bit?  (p survives ==> p.b survives?) ==")
for bit in (1, 0):
    first_fail = None
    for n in range(1, NMAX):
        nxt = set(levels[n + 1])
        bad = [p for p in levels[n] if p + (bit,) not in nxt]
        if bad:
            first_fail = (n, len(bad), len(levels[n]), bad[0])
            break
    if first_fail is None:
        print(f"  bit {bit}: ALWAYS SURVIVES at every depth 1..{NMAX-1}   <-- FIXED ESCAPE BIT")
    else:
        n, nb, tot, ex = first_fail
        print(f"  bit {bit}: fails first at depth {n}  ({nb}/{tot} nodes)  e.g. {''.join(map(str,ex))}")
print()

# ---- Q3: distribution of c and g, and the escape search cost -------------------
print("== Q3  c, g distributions at each depth (does a nonterminal node always have depth left?) ==")
for n in range(10, NMAX - 1):
    from collections import Counter
    nxt = set(levels[n + 1]); nxt2 = set(levels[n + 2])
    cc = Counter(); gg = Counter(); esc = Counter()
    for p in levels[n]:
        cl = [b for b in (0, 1) if p + (b,) in nxt]
        gl = [(b, c2) for b, c2 in product((0, 1), repeat=2) if p + (b, c2) in nxt2]
        cc[len(cl)] += 1; gg[len(gl)] += 1
        esc[tuple(cl)] += 1
    print(f"  depth {n:2d}: c-dist {dict(sorted(cc.items()))}   g-dist {dict(sorted(gg.items()))}")
    print(f"             child-set dist {dict(esc)}")
print()
print(f"runtime {time.time()-t0:.1f}s")
print()
print("READING RULES: Q1 is a census fact to depth %d, not a theorem. A FIXED escape bit in Q2" % (NMAX-1))
print("would turn the successor theorem into a one-liner. Neither substitutes for a proof.")