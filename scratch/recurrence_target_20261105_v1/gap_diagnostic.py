#!/usr/bin/env python3
"""
gap_diagnostic.py -- reproduce the finite diagnostic against the COMMITTED Lean construction.

Transcribes exactly:
    step x n      = selectOutput x n ((!B) && C)      B = rec x (2n-1), C = rec x (2n)
    selectOutput  = setFree x n (xor R0 target)       R0 = rec (setFree x n false) (2n+1)
    stages seed 0 = seed ;  stages seed (m+1) = step (stages seed m) (m+1)
    limitFree seed i = stages seed i i
    v_avoid      = NOT limitFree          (the gap law constrains v = u_empty, NOT x)

SELF-VALIDATION FIRST: by `limitFree_avoids` the reconstruction of `limitFree` must contain no 010 at
any depth. If it does, this transcription is wrong and no gap result below is meaningful.

Then: adjacent black cells in `v_avoid` at index >= 146 are a gap-law violation, since either allowed
next-black gap (3 or 5) requires the immediately following bit to be white.
"""

import sys
from itertools import product

def r_prefix(x):
    n = len(x)
    memo = {}
    def dd(i):
        return True if i % 2 == 0 else (bool(x[(i - 1) // 2]) if (i - 1) // 2 < n else None)
    def go(k, t):
        key = (k, t)
        if key in memo:
            return memo[key]
        if k == 0:
            v = False
        elif k == 1:
            v = dd(t)
        else:
            a = go(k - 1, t + 1); b = go(k - 1, t); c = go(k - 2, t)
            v = None if (a is None or b is None or c is None) else (a != (b or c))
        memo[key] = v
        return v
    return [go(k, 1) for k in range(0, 2 * n)]

def occ010_positions(r, upto):
    out = []
    for K in range(0, upto):
        if K + 3 < len(r) and r[K + 1] is False and r[K + 2] is True and r[K + 3] is False:
            out.append(K)
    return out

def step(x, n):
    """x has length n (indices 0..n-1); returns x with coordinate n appended."""
    assert len(x) == n, (len(x), n)
    probe = r_prefix(x + [False])       # == setFree x n false ; covers r[0..2n+1]
    B = probe[2 * n - 1]
    C = probe[2 * n]
    R0 = probe[2 * n + 1]
    target = (not B) and C
    bit = (R0 != target)
    return x + [bit]

N = 200
for seedbit in (0, 1):
    stages = [[bool(seedbit)]]
    for m in range(1, N + 1):
        stages.append(step(stages[m - 1], m))
    limitFree = [stages[i][i] for i in range(N + 1)]
    v_avoid = [not b for b in limitFree]

    # ---- self-validation against limitFree_avoids -------------------------------
    r = r_prefix(limitFree)
    bad = occ010_positions(r, 2 * N - 3)
    print(f"seed={seedbit}: SELF-CHECK reconstruction of limitFree has {len(bad)} occurrences of 010"
          f"  -> {'OK (matches limitFree_avoids)' if not bad else 'TRANSCRIPTION WRONG at ' + str(bad[:5])}")
    if bad:
        sys.exit(1)

    # ---- what the gap law would look at ---------------------------------------
    blacks = [i for i in range(146, N + 1) if v_avoid[i]]
    gaps = [blacks[j + 1] - blacks[j] for j in range(len(blacks) - 1)]
    bad_gaps = [(blacks[j], gaps[j]) for j in range(len(gaps)) if gaps[j] not in (3, 5)]
    print(f"seed={seedbit}: v_avoid(146..160) = {''.join('1' if v_avoid[i] else '0' for i in range(146, 161))}")
    print(f"seed={seedbit}: first blacks >=146: {blacks[:8]}")
    print(f"seed={seedbit}: gaps: {gaps[:8]}")
    print(f"seed={seedbit}: gap-law violations (gap not in {{3,5}}): {len(bad_gaps)}"
          + (f"   first at black {bad_gaps[0][0]} with gap {bad_gaps[0][1]}" if bad_gaps else ""))
    adj = [i for i in range(146, N) if v_avoid[i] and v_avoid[i + 1]]
    print(f"seed={seedbit}: ADJACENT black pairs at p>=146: {adj[:6]}"
          + (f"   e.g. v({adj[0]}) = v({adj[0]+1}) = 1" if adj else ""))
    print()