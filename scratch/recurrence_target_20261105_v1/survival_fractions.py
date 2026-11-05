#!/usr/bin/env python3
"""
survival_fractions.py -- normalized level fractions and backward descendant counts E(n,m).

Implements the reviewer's handoff. Three corrections/measurements:

  (a) NORMALIZED FRACTIONS. Survivor COUNT growth with n is not evidence of anything on its
      own, because the full binary tree also grows. The informative quantity is
      |T_W(n)| / 2^n.

  (b) E(n,m) = #{ p in T_W(n) : p has an extension in T_W(m) },   m >= n.
      For fixed n this is NON-INCREASING in m, so it distinguishes
        - many old prefixes still extendible, from
        - most old prefixes dead while a small subset supplies the later branching.
      Computed as |{ q[:n] : q in T_W(m) }|, valid because T is prefix-closed.

  (c) NESTING. T_0 subset T_1 subset T_2 subset ...  (avoiding every offset avoids the offsets
      beyond a later cutoff). So nonemptiness of T_0 at a level already implies nonemptiness of
      T_W there. The earlier W = 0..6 table is therefore ONE survival fact plus a measurement of
      how much freedom initial exceptions add -- not six independent confirmations. Reported
      accordingly.

NOT claimed: that any T_W is infinite. Growth, survival to a cap, or a repeating visible suffix
are all finite observations.
"""

import time

def r_prefix(x, n):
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

def survives(x, W):
    r = r_prefix(x, len(x))
    for K in range(W, len(r) - 3):
        if r[K + 1] == 0 and r[K + 2] == 1 and r[K + 3] == 0:
            return False
    return True

NMAX = 20
W = 0
t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    nxt = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)), W)]
    levels[n] = nxt
    frontier = nxt
    if not frontier:
        print(f"T_{W} DIED at level {n}")
        break

print(f"== T_{W} level sizes and NORMALIZED fractions (n up to {NMAX}) ==")
print(f"{'n':>3} {'|T(n)|':>8} {'2^n':>12} {'fraction':>10} {'per-bit growth':>15}")
prev = None
for n in sorted(levels):
    c = len(levels[n])
    frac = c / (2 ** n)
    growth = "" if prev in (None, 0) else f"{c / prev:.3f}"
    if n % 2 == 0 or n in (1, 13, 19, 20):
        print(f"{n:>3} {c:>8} {2**n:>12} {frac*100:>9.4f}% {growth:>15}")
    prev = c
print()

print("== E(n,m): how many level-n prefixes still have a descendant at level m ==")
print(f"{'n':>3} " + " ".join(f"{'m='+str(m):>10}" for m in (13, 16, 18, 20) if m >= n))
for n in (8, 10, 13, 16, 18):
    row = []
    for m in (13, 16, 18, 20):
        if m < n:
            row.append("     -    ")
        else:
            row.append(f"{len({q[:n] for q in levels[m]}):>10}")
    print(f"{n:>3} " + " ".join(row))
print()

print("== which level-13 prefixes persist to level 20, and do they concentrate? ==")
l13 = set(levels[13])
l20 = levels[20]
anc = {q[:13] for q in l20}
print(f"  level-13 prefixes            : {len(l13)}")
print(f"  with a descendant at level 20: {len(anc)}  ({100*len(anc)/len(l13):.1f}%)")
print(f"  level-20 prefixes            : {len(l20)}")
from collections import Counter
spread = Counter(len([q for q in l20 if q[:13] == a]) for a in anc)
print(f"  descendants-per-persistent-prefix histogram (top 6): {sorted(spread.items())[:6]}")
print(f"  max descendants from one level-13 prefix: {max(spread)}")
print()
print(f"runtime {time.time()-t0:.1f}s")
print()
print("Reading rules (stated so they are not violated later):")
print("  * growth with n is NOT infinitude; the fraction falls because 2^n grows faster.")
print("  * survival to the cap is NOT permanent extendibility.")
print("  * E(n,m) non-increasing in m is the tool for selecting candidate infinite branches.")