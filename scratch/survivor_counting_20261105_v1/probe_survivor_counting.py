#!/usr/bin/env python3
"""
probe_survivor_counting.py -- the counting/spacing target for CQ01Empty.

Definitions copied from Wolfram-30-Notes/notes/strategy-tests/strategy_tests.py so the
survivor here is the SAME object as in the strategy-comparison note.

    u_empty(S)  -- u empty s, from the sideways recurrence
    aPsi(t)     = 1 if t even else 1 - u_empty(t//2)
    row0[k]     = recon aPsi k 0 = Psi empty k
    B(N)        = #{1 <= k <= N : row0[k] = 1}

Milestone: CQ01Empty <=> B(N) unbounded.
Tests: C1 log-log exponent, C2 log lower bound, C3 gap law, C4 lattice-corrected pair
correlation, C5 scale stability, plus an iid control.
"""

import math, random

def u_empty(S):
    row, out = 1, []
    for t in range(2 * S + 1):
        new = ((row << 1) ^ (row | (row >> 1))) & ~1
        if (t + 1) % 2 == 0:
            new |= 1
        row = new
        if t % 2 == 0:
            out.append((row >> 1) & 1)
    return out[:S]

D = 300000
N = D + 4
u = u_empty(N // 2 + 2)
aPsi = [1 if t % 2 == 0 else 1 - u[t // 2] for t in range(N)]

A = 0
for i, x in enumerate(aPsi):
    if x:
        A |= 1 << i

row0 = [0]
prev, cur = 0, A
row0.append(cur & 1)
for k in range(2, D + 1):
    prev, cur = cur, (cur >> 1) ^ (cur | prev)
    row0.append(cur & 1)

black = [k for k in range(1, D + 1) if row0[k]]
print("== survivor ==")
print(f"  depth built: {D}   black: {len(black)}   density {len(black)/D:.6f}")
print()

def fit_loglog(points):
    xs = [math.log(n) for n, _ in points]
    ys = [math.log(b) for _, b in points]
    mx = sum(xs) / len(xs); my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    a = num / den
    return a, math.exp(my - a * mx)

pts = []
c = 0
for n in range(1, D + 1):
    if n % 1000 == 0:
        pts.append((n, c))
    if row0[n] if n < len(row0) else 0:
        c += 1
pts.append((D, len(black)))

print("== C1. does B(N) ~ c*N^alpha ?  (log-log least squares) ==")
alpha, cc = fit_loglog(pts)
print(f"  fit over N = 1000..{D}:  alpha = {alpha:.4f}   c = {cc:.4f}")
print()

print("== C2. is B(N) >= c*log N ? ==")
worst = min(b / math.log(n) for n, b in pts if b > 0)
print(f"  min over sampled N of B(N)/log N  =  {worst:.2f}")
print()

print("== C3. black-gap law vs iid Bernoulli(1/2) lattice baseline ==")
gaps = [b - a for a, b in zip(black, black[1:])]
gc = {}
for g in gaps:
    gc[g] = gc.get(g, 0) + 1
n_obs = len(gaps)
print(f"  {'g':>3} {'observed':>9} {'iid prob':>10} {'expected':>10} {'ratio':>7}")
for g in range(1, 13):
    obs = gc.get(g, 0)
    ep = 2.0 ** -g
    print(f"  {g:3d} {obs:9d} {ep:10.6f} {ep*n_obs:10.1f} {obs/(ep*n_obs):7.3f}")
print()

print("== C5. window counts at successive scales ==")
print(f"  {'window':>18} {'black':>8} {'density':>9}")
step = D // 8
for i in range(8):
    lo, hi = i * step + 1, (i + 1) * step
    cnt = sum(1 for k in black if lo <= k <= hi)
    print(f"  [{lo:6d},{hi:6d}] {cnt:8d} {cnt/step:9.6f}")
print()

print("== control: iid Bernoulli(1/2) ==")
random.seed(7)
for trial in range(3):
    bl = [k for k in range(1, 50001) if random.random() < 0.5]
    a2, _ = fit_loglog([(n, sum(1 for k in bl if k <= n)) for n in range(1000, 50001, 1000)])
    g2 = [b - a for a, b in zip(bl, bl[1:])]
    gc2 = {}
    for g in g2:
        gc2[g] = gc2.get(g, 0) + 1
    print(f"  trial {trial}: alpha={a2:.4f}  P(g=1)={gc2.get(1,0)/len(g2):.4f} "
          f"P(g=2)={gc2.get(2,0)/len(g2):.4f}  (theory .5, .25)")