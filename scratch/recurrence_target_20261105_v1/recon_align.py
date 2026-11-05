#!/usr/bin/env python3
"""
recon_align.py -- does my Python `go` actually equal the real `reconLeft`?

WHY THIS MATTERS.  Every tree result in this directory (level sizes, C_2, L_2, the selection rule)
was computed with a transcription of the reconstruction that I wrote from memory:

    go(0,t) = 0
    go(1,t) = d(t)          d(t) = (t even ? 1 : x[(t-1)/2])
    go(k,t) = go(k-1,t+1) XOR ((go(k-1,t) OR go(k-2,t)) ? 1 : 0)

But the real definition (CorePredicates.lean:20) is

    reconLeft a 0 r      = decide (r % 2 = 0)          <-- TRUE on even rows
    reconLeft a (d+1) r  = recoverLeftBit (reconLeft a d r) right (reconLeft a d (r+1))
                           right = d = 0 ? (r even ? false : a (r/2))
                                         : reconLeft a (d-1) r
    recoverLeftBit q right next_q = xor next_q (q || right)

Base case mismatch: mine is constant false at depth 0, the real one is `r % 2 = 0`.  If that makes
them different objects, every measured result here is about the wrong function.

This script transcribes reconLeft FAITHFULLY and compares, for small d and r, over all boundaries.
"""

import itertools

def reconLeft(a, d, r):
    """Faithful transcription of CorePredicates.reconLeft. a is a function Nat -> Bool."""
    memo = {}
    def go(dd, rr):
        key = (dd, rr)
        if key in memo:
            return memo[key]
        if dd == 0:
            v = (rr % 2 == 0)
        else:
            q = go(dd - 1, rr)
            nq = go(dd - 1, rr + 1)
            right = (False if rr % 2 == 0 else a(rr // 2)) if dd - 1 == 0 else go(dd - 2, rr)
            v = bool(nq) != (bool(q) or bool(right))
        memo[key] = v
        return v
    return go(d, r)

def go_mine(x, k, t):
    """My original transcription (frontier_footprint.py / nonterminal_closure.py)."""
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

print("== A. compare row 1:  r[k] := reconLeft a k 1   vs   go(k,1) ==")
print("   testing both candidate alignments for the boundary bits:")
print()

for label, a_of_x in (("a = x", lambda x, j: bool(x[j])),
                      ("a = NOT x", lambda x, j: not bool(x[j]))):
    diffs = []
    for x in itertools.product((0, 1), repeat=6):
        a = lambda j, x=x, f=a_of_x: f(x, j)
        for k in range(0, 11):
            if reconLeft(a, k, 1) != go_mine(x, k, 1):
                diffs.append((x, k, reconLeft(a, k, 1), go_mine(x, k, 1)))
    print(f"  alignment {label:10s}: {len(diffs)} mismatches over 64 boundaries x k=0..10")
    if diffs:
        x, k, lv, mv = diffs[0]
        print(f"      first: x={''.join(map(str,x))} k={k}  reconLeft={lv}  go={mv}")
print()

print("== B. where do they agree?  all rows t=1..4, alignment a = NOT x ==")
agree = {}
for k in range(0, 9):
    for t in range(1, 5):
        ok = all(reconLeft(lambda j, x=x: not bool(x[j]), k, t) == go_mine(x, k, t)
                 for x in itertools.product((0, 1), repeat=6))
        agree[(k, t)] = ok
for k in range(0, 9):
    print(f"  k={k}: " + "  ".join(f"t={t}:{'OK' if agree[(k,t)] else 'DIFF'}" for t in range(1, 5)))
print()

print("== C. the depth-0 base case ==")
print("  reconLeft a 0 r for r=0..7: " + str([reconLeft(lambda j: False, 0, r) for r in range(8)]))
print("  go(0,t) mine  for t=0..7:  " + str([go_mine((0,)*6, 0, t) for t in range(8)]))
print()
print("== D. consequence ==")
anydiff = any(not v for v in agree.values())
print("  row-1 disagreement above:", anydiff)