#!/usr/bin/env python3
"""
probe_survivor_counting_v2.py -- corrected version of probe_survivor_counting.py

Six corrections applied (external review, 2026-11-05):

 1. s_min = 1/mean_gap, NOT mean_gap. With mean gap ~ 1.9978, s_min ~ 0.5005.
    The original report said "~2" -- reciprocal backwards.
 2. Three statistics are distinct and were conflated: consecutive-gap histogram,
    indicator autocorrelation, and the point-process pair correlation over ALL pairs.
    Montgomery's g(s) is the third. Computed properly here.
 3. "|C(h)| < 0.005 at every lag up to 200" overstated: only 13 lags were evaluated.
    All 200 are evaluated here, with the fair-coin noise scale 1/sqrt(N) alongside.
 4. The sampled-count loop recorded B(n-1) instead of B(n). Fixed.
 5. A shared statistic does not invalidate a proof about Rule 30. Corrected in the
    report; nothing to compute.
 6. A minimum over sampled multiples of 1000 is not a proof of an inequality; a fitted
    exponent is not a proved exponent. Both are labelled as measurements here.

Relation used for the pair correlation (stationary binary, density p):
    g_lattice(h) = E[X_k X_{k+h}] / p^2 = 1 + ((1-p)/p) * C(h),   h != 0
so C(h) = 0 gives g_lattice = 1 exactly -- the iid baseline is 1, not a delta.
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
m = len(black)
p = m / D
g_mean = (black[-1] - black[0]) / (m - 1)

print("== survivor, and the numbers the earlier report got wrong ==")
print(f"  black {m} of {D}, density p = {p:.7f}")
print(f"  fair-coin expected {D*0.5:.0f}, sd {math.sqrt(D*0.25):.2f}, z = {(m-D*0.5)/math.sqrt(D*0.25):+.3f}")
print(f"  mean gap (exact, endpoints) = {g_mean:.6f}")
print(f"  s_min = 1/mean_gap         = {1/g_mean:.6f}    <-- report said ~2, WRONG")
print(f"  fair-coin correlation noise = 1/sqrt(N) = {1/math.sqrt(D):.6f}")
print()

# ---------------------------------------------------------------- fixed counting loop
print("== C1/C2 corrected: B(N) with the count for the SAME n (old code recorded B(n-1)) ==")
pts = []
count = 0
for n in range(1, D + 1):
    count += row0[n]
    if n % 1000 == 0:
        pts.append((n, count))

def fit_loglog(points):
    xs = [math.log(n) for n, _ in points]
    ys = [math.log(b) for _, b in points]
    mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
    num = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    den = sum((x-mx)**2 for x in xs)
    a = num/den
    return a, math.exp(my - a*mx)

alpha, c = fit_loglog(pts)
print(f"  alpha = {alpha:.4f}   c = {c:.4f}   (fitted, NOT proved)")
worst = min(b/math.log(n) for n, b in pts if b > 0)
print(f"  min over sampled N of B(N)/log N = {worst:.2f}  (sampled only, not all N)")
print()

# ---------------------------------------------------------------- all 200 lags
print("== C4 corrected: indicator autocorrelation at ALL lags 1..200 ==")
ind = [0]*(D+1)
for k in black:
    ind[k] = 1
C = {}
for h in range(1, 201):
    num = sum((ind[k]-p)*(ind[k+h]-p) for k in range(1, D-h+1))/(D-h)
    C[h] = num/(p*(1-p))
mx = max(abs(v) for v in C.values())
arg = max(range(1, 201), key=lambda h: abs(C[h]))
print(f"  max |C(h)| over ALL 200 lags = {mx:.6f} at h = {arg}")
print(f"  fair-coin noise scale        = {1/math.sqrt(D):.6f}")
print(f"  ratio max/noise              = {mx*math.sqrt(D):.2f}")
print("  lags with |C(h)| > 3x noise:", sorted(h for h in C if abs(C[h])*math.sqrt(D) > 3))
print()

# ---------------------------------------------------------------- proper pair correlation
print("== C4b NEW: distinct-pair correlation over ALL pairs, not just consecutive ==")
print("  g_lattice(h) = 1 + ((1-p)/p) * C(h);  iid baseline is 1, not a delta")
print(f"  ((1-p)/p) = {(1-p)/p:.6f}")
print(f"  {'h':>4} {'C(h)':>10} {'g_lat(h)':>10} {'dev from 1':>11}")
for h in (1, 2, 3, 5, 10, 20, 50, 100, 200):
    gl = 1 + ((1-p)/p)*C[h]
    print(f"  {h:4d} {C[h]:+10.6f} {gl:10.6f} {gl-1:+11.6f}")
print()
print("  Reading: g_lat(h) - 1 is small at every tested h. Under Montgomery's")
print("  normalisation that is 'no cluster structure at those separations'. It is NOT")
print("  the continuous zeta g(s): the zeta function is indexed by normalised")
print("  separation s = h / mean_gap with a continuous support, and the comparison")
print("  below the lattice cutoff s < s_min is unreachable by construction.")
print(f"  lattice cutoff: s_min = {1/g_mean:.6f}; lags h = 1..200 map to s = {1/g_mean:.4f} .. {200/g_mean:.2f}")

# ---------------------------------------------------------------- consecutive gaps only
print()
print("== C3 corrected: consecutive-gap ratio is 0.99977, not '1.000' ==")
gaps = [b-a for a, b in zip(black, black[1:])]
gc = {}
for g in gaps:
    gc[g] = gc.get(g, 0)+1
n_obs = len(gaps)
for g in (1, 2, 3, 4, 5):
    obs = gc.get(g, 0)
    exp = 2.0**-g * n_obs
    print(f"  g={g}: observed {obs:6d}  iid {exp:9.1f}  ratio {obs/exp:.6f}")
print("  Note: the consecutive-gap law P(gap=g) = 2^-g is a statement about GAPS, i.e.")
print("  about adjacent blacks. It is NOT Montgomery's pair correlation, which counts")
print("  all pairs. The 0.9998 ratio here says adjacent blacks appear at the iid rate;")
print("  it says nothing directly about repulsion at other separations.")