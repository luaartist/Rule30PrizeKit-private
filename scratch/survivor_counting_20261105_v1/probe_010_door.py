#!/usr/bin/env python3
"""
probe_010_door.py -- the one door not yet measured: does 010 recur, and does its
recurrence have structure a proof could use?

The chain, all kernel-checked in the research tree:
    recon_row1_010_forces          : row1 K+1..K+3 = 0,1,0  ->  row0[K+4] = true
    unbounded010_not_rowZeroFinite : Unbounded010 a  ->  not RowZeroFinite a W
    CQ01Empty_iff_rowZero          : CQ01Empty <-> forall W, not RowZeroFinite aPsi W
So Unbounded010 aPsi closes CQ01Empty. That is the open lemma.

What is UNMEASURED is whether the 010 occurrences have any structure that could make
Unbounded010 provable. Three questions:

  Q1  Are there infinitely many? (necessary, and all a finite run can suggest)
  Q2  Do the gaps GROW (as iid would: max gap ~ log N) or stay BOUNDED? A uniform gap
      bound would give Unbounded010 outright.
  Q3  Is there any structure in the gap sequence itself -- autocorrelation, gap
      distribution vs iid -- that is NOT what a fair coin gives?

Previously reported to depth 200,000: 25,160 occurrences, max gap 82. The iid rate for
a 3-bit pattern is 1/8, so 25,160/200,000 = 0.1258 is already at the iid expectation.
That is why Q3 matters: if the gaps are iid, then the recurrence question is a
pseudorandomness question, and if they are NOT iid there may be a usable invariant.
"""

import math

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

D = 400000
N = D + 4
u = u_empty(N // 2 + 2)
aPsi = [1 if t % 2 == 0 else 1 - u[t // 2] for t in range(N)]
A = 0
for i, x in enumerate(aPsi):
    if x:
        A |= 1 << i

row0 = [0]
row1 = [0]
prev, cur = 0, A
row0.append(cur & 1)
row1.append((cur >> 1) & 1)
for k in range(2, D + 1):
    prev, cur = cur, (cur >> 1) ^ (cur | prev)
    row0.append(cur & 1)
    row1.append((cur >> 1) & 1)

# 010 at offset K means row1[K+1], row1[K+2], row1[K+3] = 0, 1, 0
occ = [K for K in range(0, D - 3)
       if row1[K+1] == 0 and row1[K+2] == 1 and row1[K+3] == 0]

print(f"== survivor to depth {D} ==")
print(f"  black row0: {sum(row0[1:])}   black row1: {sum(row1[1:])}")
print(f"  010 occurrences: {len(occ)}   rate {len(occ)/D:.6f}   (iid 3-bit rate = 0.125)")
print()

print("== Q1/Q2: gap structure ==")
gaps = [b - a for a, b in zip(occ, occ[1:])]
gn = len(gaps)
gmean = sum(gaps) / gn
print(f"  first {occ[0]}, last {occ[-1]}, count {len(occ)}, gaps {gn}")
print(f"  mean gap {gmean:.4f}  (iid expectation 8)")
print(f"  max gap  {max(gaps)}")
print()
print("  record gaps vs depth (does the max grow like log N?)")
rec, best = [], 0
for i, g in enumerate(gaps):
    if g > best:
        best = g
        rec.append((occ[i+1], g))
for pos, g in rec[-12:]:
    print(f"    at depth {pos:7d}: gap {g:4d}   log(depth) = {math.log(pos):.2f}   gap/log = {g/math.log(pos):.2f}")
print()

print("== Q3: is the gap sequence itself structured? ==")
gm = gmean
var = sum((g - gm)**2 for g in gaps) / gn
print(f"  variance {var:.4f}   (iid geometric(1/8) variance = {(1-0.125)/0.125**2:.2f})")
print("  gap distribution vs geometric(1/8):")
for g in (1, 2, 3, 5, 8, 13, 21):
    obs = sum(1 for x in gaps if x == g) / gn
    exp = (7/8)**(g-1) * (1/8)
    print(f"    gap={g:2d}: observed {obs:.5f}  iid {exp:.5f}  ratio {obs/exp:.3f}")
print()
print("  autocorrelation of the gap sequence:")
for h in (1, 2, 3, 5, 8, 13, 21, 34):
    num = sum((gaps[i]-gm)*(gaps[i+h]-gm) for i in range(gn-h))/(gn-h)
    print(f"    h={h:3d}: C={num/var:+.5f}   (noise ~ {1/math.sqrt(gn):.5f})")
print()

print("== the forcing check, restated ==")
bad = sum(1 for K in occ if K + 4 <= D and row0[K+4] != 1)
print(f"  occurrences whose forced cell row0[K+4] is NOT black: {bad}")
print(f"  (kernel-checked lemma says this must be 0; measured {bad})")
print()

print("== how much of row0 do the 010s explain? ==")
forced = set(K+4 for K in occ if K+4 <= D)
blk = set(k for k in range(1, D+1) if row0[k])
print(f"  row0 black {len(blk)}, forced by some 010 {len(forced & blk)} "
      f"= {100*len(forced & blk)/len(blk):.1f}%")
print("  so >=70% of black cells have no 010 behind them: 011110 -> K+7 is the only")
print("  other minimal fixed-forcing window up to length 8.")