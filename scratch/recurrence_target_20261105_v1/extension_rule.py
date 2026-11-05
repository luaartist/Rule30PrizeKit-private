#!/usr/bin/env python3
"""
extension_rule.py -- hunt for a CLOSED extension rule over the persistent prefixes.

Protocol (from the handoff):
  1. preserve the ACTUAL persistent prefix set, not just its count;
  2. record surviving extension blocks per prefix;
  3. look for a common rule: one fixed block, a finite choice of blocks, or a recursive rule;
  4. test candidate rules on the full reconstruction state;
  5. promote only a rule with a proved invariant.

Also emitted: the FULL descendant-count distribution over the 169 persistent level-13
prefixes (the earlier mean/max does not establish "branching is even"), and whether the
sets at m = 16, 18, 20 are literally the same 169 prefixes (nested sets, so equal counts
should mean equal sets -- verified here rather than assumed).

CERTIFICATE SHAPE being sought:
    p0 in S,   p in S => p*e(p) in S,   |e(p)| >= 1
with S a family of prefixes closed under extension. Iterating gives an infinite avoiding
boundary. NOTHING here promotes a finite observation to such a certificate.
"""

import time
from collections import Counter


def itertools_product(k):
    if k == 0:
        yield ()
        return
    for rest in itertools_product(k - 1):
        yield (0,) + rest
        yield (1,) + rest


def r_prefix(x, n):
    memo = {}
    def d(idx):
        if idx % 2 == 0:
            return 1
        s = (idx - 1) // 2
        return x[s] if s < len(x) else None
    def go(kk, tt):
        key = (kk, tt)
        if key in memo: return memo[key]
        if kk == 0: v = 0
        elif kk == 1: v = d(tt)
        else:
            a = go(kk-1, tt+1); b = go(kk-1, tt); c = go(kk-2, tt)
            v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
        memo[key] = v
        return v
    return [go(k, 1) for k in range(0, 2*n)]

def survives(x, W):
    r = r_prefix(x, len(x))
    for K in range(W, len(r) - 3):
        if r[K+1] == 0 and r[K+2] == 1 and r[K+3] == 0:
            return False
    return True

NMAX = 20
W = 0
t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    frontier = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)), W)]
    levels[n] = frontier
    if not frontier:
        print(f"DIED at {n}"); break

# --- persistent level-13 prefixes and the sets at m = 16, 18, 20 -----------------
S13 = levels[13]
def ancestors_at(m):
    return {q[:13] for q in levels[m]}
a16, a18, a20 = ancestors_at(16), ancestors_at(18), ancestors_at(20)

print("== are the m=16,18,20 ancestor sets literally the same 169 prefixes? ==")
print(f"  |S13| = {len(S13)}   |anc(16)| = {len(a16)}   |anc(18)| = {len(a18)}   |anc(20)| = {len(a20)}")
print(f"  anc(16) == anc(18) : {a16 == a18}")
print(f"  anc(18) == anc(20) : {a18 == a20}")
print(f"  anc(20) subset of S13 : {a20 <= set(S13)}")
P = sorted(a20)
print(f"  persistent set size P = {len(P)}")
print()

# --- full descendant distribution -------------------------------------------------
desc = Counter()
for q in levels[20]:
    desc[q[:13]] += 1
dist = Counter(desc[a] for a in P)
print("== FULL descendant-count distribution over the 169 persistent prefixes ==")
print(f"  total descendants accounted: {sum(desc.values())}  (= |T_0(20)| ? {len(levels[20])})")
print(f"  prefixes contributing 0 descendants: {len(P) - len(desc)}")
counts_sorted = sorted(desc.values())
n = len(counts_sorted)
print(f"  min {counts_sorted[0]}  median {counts_sorted[n//2]}  mean {sum(counts_sorted)/n:.2f}  max {counts_sorted[-1]}")
print(f"  histogram (descendants -> #prefixes), first 12: {sorted(dist.items())[:12]}")
print(f"  histogram tail: {sorted(dist.items())[-4:]}")
print()

# --- candidate extension blocks ---------------------------------------------------
def survives_long(prefix, extra, upto):
    """does prefix+extra survive with all determinate checks up to level `upto`?"""
    x = list(prefix) + list(extra)
    if len(x) > upto:
        return None
    return survives(x, W)

print("== candidate uniform extension blocks b over ALL persistent prefixes ==")
print("   (check: p*b survives at level 13+|b| for every p in P)")
print()
winners = []
for k in (1, 2, 3):
    for bits in itertools_product(k):
        b = tuple(bits)
        ok = 0
        bad = None
        for p in P:
            if survives(list(p) + list(b), W):
                ok += 1
            elif bad is None:
                bad = p
        status = "ALL" if ok == len(P) else f"{ok}/{len(P)}"
        if ok == len(P):
            winners.append(b)
        print(f"   b={''.join(map(str,b)):<4} : {status}"
              + ("" if ok == len(P) else f"   first failure p={''.join(map(str,bad))}"))
print()
print(f"  blocks that work for EVERY persistent prefix: {[ ''.join(map(str,w)) for w in winners ] or 'NONE'}")
print(f"  runtime {time.time()-t0:.1f}s")


def itertools_product(k):
    if k == 0:
        yield ()
        return
    for rest in itertools_product(k - 1):
        yield (0,) + rest
        yield (1,) + rest