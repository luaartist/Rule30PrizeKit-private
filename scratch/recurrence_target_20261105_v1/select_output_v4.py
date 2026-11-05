#!/usr/bin/env python3
"""
select_output_v4.py -- frontier selection rule, ONE r_prefix per step.

After choosing x_n, the only r-index that changes is 2n+1 (r[2n+1] = x_n XOR phi instead of phi),
so both new windows can be checked against the probe array directly. No second r_prefix.

Rule:  D := (not B) and C   with A=r[2n-2], B=r[2n-1], C=r[2n];   x_n := D XOR phi_{2n+1}
"""

import time

def r_prefix(x):
    n = len(x)
    memo = {}
    def dd(i):
        return 1 if i % 2 == 0 else (x[(i - 1) // 2] if (i - 1) // 2 < n else None)
    def go(k, t):
        key = (k, t)
        if key in memo:
            return memo[key]
        if k == 0:
            v = 0
        elif k == 1:
            v = dd(t)
        else:
            a = go(k - 1, t + 1); b = go(k - 1, t); c = go(k - 2, t)
            v = None if (a is None or b is None or c is None) else (a ^ (1 if (b or c) else 0))
        memo[key] = v
        return v
    return [go(k, 1) for k in range(0, 2 * n)]

def survives(x):
    r = r_prefix(x)
    for i in range(1, len(r) - 2):
        if r[i] == 0 and r[i+1] == 1 and r[i+2] == 0:
            return False
    return True

t0 = time.time()
SEED, STEPS = 8, 60
levels = {0: [()]}
for n in range(1, SEED + 1):
    levels[n] = [p + (b,) for p in levels[n-1] for b in (0, 1)
                 if survives(list(p + (b,)))]
seeds = [p for p in levels[SEED] if survives(list(p + (0,))) or survives(list(p + (1,)))]
print(f"== P0  depth {SEED}: {len(levels[SEED])} nodes, {len(seeds)} nonterminal ==")
pre_bad = 0
for p in seeds:
    q = r_prefix(list(p) + [0]); n = len(p)
    if (q[2*n-2], q[2*n-1], q[2*n]) == (0, 1, 0):
        pre_bad += 1
print(f"  (A,B,C)==010 among nonterminal seeds: {pre_bad}  (precondition "
      f"{'HOLDS' if pre_bad == 0 else 'FAILS'})")
print()

print(f"== P1  greedy rule, {STEPS} steps from every seed ==")
ok = 0; died = []
for p in seeds:
    x = list(p); alive = True
    for _ in range(STEPS):
        n = len(x)
        q = r_prefix(x + [0])            # r[0..2n+1] with x_n = 0
        A, B, C, phi = q[2*n-2], q[2*n-1], q[2*n], q[2*n+1]
        D = (1 - B) & C
        x.append(D ^ phi)
        # new windows with r[2n+1] replaced by D
        if (A == 0 and B == 1 and C == 0) or (B == 0 and C == 1 and D == 0):
            died.append((p, len(x), "ABC" if (A, B, C) == (0, 1, 0) else "BCD"))
            alive = False; break
    if alive:
        ok += 1
print(f"  survived: {ok}/{len(seeds)}")
if died:
    print(f"  first death: seed {''.join(map(str,died[0][0]))} len {died[0][1]} window {died[0][2]}")
print()

print(f"== P2  contrast: fixed bits, same seeds, {STEPS} steps ==")
for fixed in (0, 1):
    okf = 0; fd = None
    for p in seeds:
        x = list(p); alive = True
        for _ in range(STEPS):
            n = len(x)
            q = r_prefix(x + [fixed])
            if (q[2*n-2] == 0 and q[2*n-1] == 1 and q[2*n] == 0) or \
               (q[2*n-1] == 0 and q[2*n] == 1 and q[2*n+1] == 0):
                fd = fd or (p, len(x) + 1); alive = False; break
            x.append(fixed)
        if alive:
            okf += 1
    print(f"  fixed bit {fixed}: {okf}/{len(seeds)} survive" +
          ("" if fd is None else f"   first death at length {fd[1]}"))
print()

best = max(seeds, key=len)
print(f"== P3  full independent re-check of one long greedy run ==")
x = list(best)
for _ in range(STEPS):
    n = len(x)
    q = r_prefix(x + [0])
    D = (1 - q[2*n-1]) & q[2*n]
    x.append(D ^ q[2*n+1])
print(f"  seed {''.join(map(str,best))} extended to {len(x)} bits; survives (fresh check) = {survives(x)}")
print()
print(f"runtime {time.time()-t0:.1f}s")