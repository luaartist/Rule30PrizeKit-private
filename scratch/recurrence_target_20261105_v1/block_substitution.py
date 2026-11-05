#!/usr/bin/env python3
"""
block_substitution.py -- is there a fixed WORD w with  p alive => p.w alive ?

WHY. Two results close off the obvious routes:
  * no fixed escape BIT (Q2): bit 1 fails on `11`, bit 0 on `0`;
  * the frontier phi_k has UNBOUNDED footprint (Q4): no finite case split on frontier state.

So the successor theorem cannot be a finite state check on (rho, psi). But closure does not need a
single bit. If some fixed block w = w_1..w_L satisfies

    p in T_W  ==>  p.w in T_W

for every p, then p . w . w . w . ... is an infinite path in T_W at once -- a one-line closure, no
case split on state, no quotient, no Myhill-Nerode. That is exactly a BLOCK SUBSTITUTION rule, which
is also the renormalisation shape the earlier hunt was looking for.

This script tests every word w of length 1..5 for the implication, at every depth, and records the
first failure as a witness.

CAVEAT: a window W and a depth range are both finite. A word that works to depth 20 is not proved.
The output is a candidate rule, with the exact obstruction where it fails.
"""

import itertools, time

def r_prefix(x):
    n = len(x)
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
    return [go(k, 1) for k in range(0, 2 * n)]

def survives(x, W=0):
    r = r_prefix(x)
    for K in range(W, len(r) - 3):
        if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0:
            return False
    return True

NMAX = 19
t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    frontier = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)))]
    levels[n] = frontier
    if not frontier:
        print("TREE DIED at depth", n); break

print(f"== level sizes to n={NMAX} ==  (nodes checked as parents: depths 8..{NMAX-5}) ==")
print("   " + "  ".join(f"{n}:{len(levels[n])}" for n in range(10, NMAX+1)))
print()
print("== fixed-block test:  p NONTERMINAL ==> p.w alive ?  ==")
print("   (restricted to p with c(p)>0 -- a terminal node has no live extension by definition,")
print("    and including those wastes the whole test on the first dead end)")
print()
print(f"{'w':>8}  {'verdict':<38} {'nodes':>7}")
print("  " + "-" * 62)
winners = []
for L in range(1, 6):
    for w in itertools.product((0, 1), repeat=L):
        words = "".join(map(str, w))
        total = 0
        firstfail = None
        for n in range(8, NMAX - L + 1):
            ext = set(levels[n + L])
            nxt = set(levels[n + 1])
            for p in levels[n]:
                if p + (0,) not in nxt and p + (1,) not in nxt:
                    continue          # terminal: not in S
                total += 1
                if p + w not in ext:
                    firstfail = (n, p)
                    break
            if firstfail:
                break
        if firstfail is None:
            print(f"{words:>8}  {'ALWAYS  <-- BLOCK SUBSTITUTION':<38} {total:>7}")
            winners.append(words)
        else:
            n_, p_ = firstfail
            ex = "".join(map(str, p_)) if len(p_) < 20 else ".." + "".join(map(str, p_[-14:]))
            print(f"{words:>8}  fails depth {n_:2d}, e.g. {ex:<18} {total:>7}")
print()
if winners:
    print("CANDIDATE BLOCK SUBSTITUTION RULES:", winners)
    print()
    print("Consequence: for the shortest winner w,  p . w . w . w . ...  is an infinite path in T_W,")
    print("hence an infinite boundary in the rigidity-only class, by induction -- PROVIDED the")
    print("implication is proved for all depths, not measured to depth %d." % (NMAX - len(winners[0])))
else:
    print("No fixed block of length <= 5 works. Closure needs a context-dependent argument, or a")
    print("longer block (test L >= 6), or the count law c>0 => g>0 proved directly.")
print()
print(f"runtime {time.time()-t0:.1f}s")