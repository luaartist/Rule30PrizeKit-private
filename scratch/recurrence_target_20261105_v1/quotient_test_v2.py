#!/usr/bin/env python3
"""
quotient_test_v2.py -- repair the quotient measurement of quotient_test.py (009e5ec).

WHAT WAS WRONG THERE
`quotient_test.py` measured

    sig_h(p) = (#surviving descendants at n+1, ..., n+h)

a COUNT of descendants, not a class of continuations. Counting cannot see WHICH words are
legal. The two height-2 continuation trees

    A = {0, 1, 00, 10}          B = {0, 1, 00, 01}

both have sig_2 = (2, 2), yet `10` is legal in A and not in B, and `01` is legal in B and
not in A. So "6 classes at h=2" is six classes of aggregate counts and establishes nothing
about continuation equivalence.

Second, independent of the first: for FIXED h there are only finitely many feasible count
vectors whatever the tree does. At h=2 the ceiling is 9 pairs (a,b) with a in {0,1,2} and
b in {0..2a}. Observing 6 of 9 is a census of a 9-element set, not compression, and no
measurement of this shape can separate finite-state from infinite-state dynamics.

WHAT v2 MEASURES INSTEAD
    L_H(p) = { w in {0,1}^{<=H} : p.w survives }              labelled continuation language
    R_H(p) = canonical form of the height-H subtree under p    recursive shape, labels kept
    C_H(p) = (#descendants at n+1, ..., n+H)                   the old count vector, contrast

and then it TESTS the congruence a finite transition quotient requires:

    q(p) = q(p')  =>  [ pb survives <=> p'b survives ]  and  q(pb) = q(p'b)  for b = 0,1

A class COUNT is not a quotient. A transition table is. This script produces the table or
an explicit counterexample witness; it never assumes the table exists.
"""

import time
from collections import Counter, defaultdict
from itertools import product

W = 0
NMAX = 18


def r_prefix(x, n, W=0):
    """odd-time column prefix, identical to quotient_test.py"""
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
            a = go(kk - 1, tt + 1); b = go(kk - 1, tt); c = go(kk - 2, tt)
            v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
        memo[key] = v
        return v

    return [go(k, 1) for k in range(0, 2 * n)]


def survives(x, W=0):
    r = r_prefix(x, len(x), W)
    for K in range(W, len(r) - 3):
        if r[K + 1] == 0 and r[K + 2] == 1 and r[K + 3] == 0:
            return False
    return True


t0 = time.time()
levels = {0: [()]}
frontier = [()]
for n in range(1, NMAX + 1):
    frontier = [p + (b,) for p in frontier for b in (0, 1) if survives(list(p + (b,)), W)]
    levels[n] = frontier
    if not frontier:
        print("tree died at depth", n)
        break

ALIVE = set()
for n in levels:
    ALIVE |= set(levels[n])

print(f"== T_{W} level sizes to n={NMAX} ==")
print("   " + "  ".join(f"{n}:{len(levels[n])}" for n in range(10, NMAX + 1)))
print()

# ---------------------------------------------------------------------------------
# A. count vector C_H -- reproduces quotient_test.py, and shows the feasible ceiling
# ---------------------------------------------------------------------------------

print("== A. count vector C_H(p) = (#desc at n+1, ..., #desc at n+H)   [old measure] ==")
count_vec_sets = {}
for H in (1, 2, 3, 4):
    seen_global = set()
    rows = []
    for n in range(10, NMAX - H + 1):
        per_k = {k: Counter(q[:n] for q in levels[n + k]) for k in range(1, H + 1)}
        sigs = Counter(tuple(per_k[k].get(p, 0) for k in range(1, H + 1)) for p in levels[n])
        seen_global |= set(sigs)
        rows.append((n, len(sigs), len(levels[n])))
    count_vec_sets[H] = seen_global
    print(f"  H={H}: classes per depth " + ", ".join(f"n={n}:{c}" for n, c, _ in rows))
    print(f"        distinct vectors over ALL depths: {len(seen_global)}")
    print(f"        vectors: {sorted(seen_global)}")
print()

print("  feasible ceiling for the count vector, by construction (DP over coordinates):")
for H in (1, 2, 3, 4):
    cnt = {a: 1 for a in (0, 1, 2)}        # a surviving prefix has 0,1,2 surviving children
    for _ in range(H - 1):
        cnt = {b: sum(c for a, c in cnt.items() if b <= 2 * a) for b in range(0, 4 * 2 ** (H - 2) + 1)}
        cnt = {b: c for b, c in cnt.items() if c}
    total = sum(cnt.values())
    print(f"    H={H}: at most {total:3d} feasible count vectors "
          f"(coord 0..2, next 0..2*prev);  observed {len(count_vec_sets[H])}")
print()

# ---------------------------------------------------------------------------------
# B. labelled continuation language L_H
# ---------------------------------------------------------------------------------

def lang(p, H):
    """set of nonempty words w, |w| <= H, with p.w in T_W"""
    out = set()
    for k in range(1, H + 1):
        for w in product((0, 1), repeat=k):
            if p + w in ALIVE:
                out.add(w)
    return frozenset(out)


print("== B. labelled continuation language L_H(p) = { w : |w|<=H, p.w survives } ==")
lang_sets = {}
for H in (1, 2, 3, 4):
    per_depth = {n: {lang(p, H) for p in levels[n]}
                 for n in range(10, NMAX - H + 1)}
    lang_sets[H] = per_depth
    depths = sorted(per_depth)
    print(f"  H={H}: classes per depth " + ", ".join(f"n={n}:{len(per_depth[n])}" for n in depths))
    common = set.intersection(*per_depth.values())
    union = set.union(*per_depth.values())
    print(f"        same class SET at every depth? {common == union} "
          f"(intersection {len(common)}, union {len(union)})")
    print(f"        saturation: max per-depth {max(len(per_depth[d]) for d in depths)}"
          f" of union {len(union)}")
print()

# ---------------------------------------------------------------------------------
# C. recursive subtree shape R_H -- the object a genuine quotient would identify
# ---------------------------------------------------------------------------------

shape_memo = {}


def shape(p, H):
    key = (p, H)
    if key in shape_memo:
        return shape_memo[key]
    if H == 0:
        v = "o"                                   # a live node, no further info retained
    else:
        left = shape(p + (0,), H - 1) if p + (0,) in ALIVE else None
        right = shape(p + (1,), H - 1) if p + (1,) in ALIVE else None
        v = (left, right)
    shape_memo[key] = v
    return v


print("== C. subtree shape R_H(p) = canonical height-H subtree under p (labels kept) ==")
shape_sets = {}
for H in (1, 2, 3, 4):
    per_depth = {n: {shape(p, H) for p in levels[n]}
                 for n in range(10, NMAX - H + 1)}
    shape_sets[H] = per_depth
    depths = sorted(per_depth)
    print(f"  H={H}: classes per depth " + ", ".join(f"n={n}:{len(per_depth[n])}" for n in depths))
    common = set.intersection(*per_depth.values())
    union = set.union(*per_depth.values())
    print(f"        same class SET at every depth? {common == union} "
          f"(intersection {len(common)}, union {len(union)})")
print()

# ---------------------------------------------------------------------------------
# D. congruence test -- the decisive one
# ---------------------------------------------------------------------------------

def countvec(p, H):
    m = len(p)
    return tuple(sum(1 for q in levels[m + k] if q[:m] == p) for k in range(1, H + 1))


def congruence(keyfn, n, label):
    groups = defaultdict(list)
    for p in levels[n]:
        groups[keyfn(p)].append(p)

    violations = []
    for k, ps in groups.items():
        if len(ps) < 2:
            continue
        for b in (0, 1):
            outcomes = set()
            for p in ps:
                ch = p + (b,)
                outcomes.add((True, keyfn(ch)) if ch in ALIVE else (False, None))
            if len(outcomes) > 1:
                violations.append((k, b, ps, outcomes))
    multi = sum(1 for ps in groups.values() if len(ps) > 1)
    print(f"  {label:>24} @ n={n}: {len(groups):3d} classes, {multi:3d} with >=2 members, "
          f"{len(violations):3d} congruence violation(s)")
    return groups, violations


def witness(violations, showkey):
    """print the explicit counterexample a failed congruence hands you"""
    if not violations:
        return
    k, b, ps, outcomes = violations[0]
    p, p2 = ps[0], ps[1]
    print(f"    witness: p={''.join(map(str, p))}   p'={''.join(map(str, p2))}   "
          f"shared class = {showkey(k)}   appended bit = {b}")
    for q in (p, p2):
        ch = q + (b,)
        tag = "survives" if ch in ALIVE else "BLOCKED"
        print(f"      {''.join(map(str, q))}.{b} -> {tag}")
    print(f"    distinct (survives, child class) outcomes: {len(outcomes)}")
    return


print("== D. congruence test: does q(p)=q(p') force identical labelled children? ==")
NQ = 14

g, v = congruence(lambda p: countvec(p, 2), NQ, "C_2 (old measure)")
witness(v, lambda k: k)
print()

for H in (1, 2, 3):
    g, v = congruence(lambda p, H=H: lang(p, H), NQ, f"L_{H} (continuation words)")
    witness(v, lambda k: f"{len(k)} legal words")
print()

for H in (1, 2):
    g, v = congruence(lambda p, H=H: shape(p, H), NQ, f"R_{H} (subtree shape)")
    witness(v, lambda k: "shape")
print()

# does any class family at all satisfy congruence on a wider depth window?
def nviol(keyfn, n):
    groups = defaultdict(list)
    for p in levels[n]:
        groups[keyfn(p)].append(p)
    c = 0
    for k, ps in groups.items():
        if len(ps) < 2:
            continue
        for b in (0, 1):
            outs = set()
            for p in ps:
                ch = p + (b,)
                outs.add((True, keyfn(ch)) if ch in ALIVE else (False, None))
            if len(outs) > 1:
                c += 1
    return c


print("  total violations over all tested depths (0 would permit a quotient):")
for H in (1, 2, 3):
    tot = sum(nviol(lambda p, H=H: lang(p, H), n) for n in range(10, NMAX - H))
    print(f"    L_{H}: {tot}")
tot = sum(nviol(lambda p: shape(p, 2), n) for n in range(10, NMAX - 2))
print(f"    R_2: {tot}")
print()

# ---------------------------------------------------------------------------------
# D2. horizon-decreasing compatibility -- the one compatibility that DOES hold
# ---------------------------------------------------------------------------------

print("== D2. horizon-decreasing compatibility (this one is true, and it is true by construction) ==")
print("  R_H(p) = (R_{H-1}(p.0) if p.0 alive else None,  R_{H-1}(p.1) if p.1 alive else None)")
print("  So R_H(p) DETERMINES the child's R_{H-1}(p.b). No information is lost -- but the")
print("  horizon drops by one at every transition. A horizon that drops cannot be iterated at")
print("  fixed horizon, which is exactly what section D's failures say.")

assert_ok = True
checks = 0
for n in range(10, NMAX - 3):
    for p in levels[n]:
        for b in (0, 1):
            ch = p + (b,)
            if ch not in ALIVE:
                continue
            checks += 1
            if shape(ch, 2) != shape(p, 3)[b]:
                assert_ok = False
print(f"  verified on {checks} parent/child pairs (depth 10..{NMAX - 4}): "
      f"child R_2 == parent R_3 component -> {assert_ok}")
print()

# ---------------------------------------------------------------------------------
# E. growth of level sizes -- what would justify "infinitely many nodes"
# ---------------------------------------------------------------------------------

print("== E. level size growth ==")
ns = [n for n in range(10, NMAX + 1)]
for i in range(1, len(ns)):
    a, b = ns[i - 1], ns[i]
    print(f"  |L_{b:2d}|/|L_{a:2d}| = {len(levels[b]) / len(levels[a]):.4f}")
print()

print(f"runtime {time.time() - t0:.1f}s")
print()
print("READING RULES")
print("  * constant class count AND an identical class SET across depths = candidate quotient.")
print("    A count that merely stops growing is not.")
print("  * one congruence violation kills that candidate as a transition system, with witness.")
print("  * no finite quotient is proved or refuted here; nothing about T_0 finiteness.")

print()
