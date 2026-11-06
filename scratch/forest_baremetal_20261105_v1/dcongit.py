#!/usr/bin/env python3
"""dcongit.py -- verify the corrections: the Delta c identity is exact but NOT symmetric,
and the symmetry failure is a conditional law.

  Delta c = l ^ r ^ (c & r)                      exact
  swap l,r  ->  l ^ r ^ (c & l)                  difference = c & (l ^ r)
  c = 0  ->  Delta c = l ^ r                     symmetric
  c = 1  ->  Delta c = l        (since r ^ r = 0) ==> c_{t+1} = 1 ^ l = NOT x_t(-1)

Also re-check the light-cone integer bound T+P >= floor(D/2)+1 against the measured pairs.
"""
T, W = 900, 900
cur = [0]*(2*W+1); cur[W] = 1
rows = []
for _ in range(T+1):
    rows.append(list(cur))
    nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        a = cur[x-1] if x else 0
        b = cur[x]
        d = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = a ^ (1 if (b or d) else 0)
    cur = nxt
C = lambda t: rows[t][W]
L = lambda t: rows[t][W-1]
R = lambda t: rows[t][W+1]

bad1 = bad2 = bad3 = bad4 = 0
n_c1 = n_c0 = 0
for t in range(T):
    c, l, r = C(t), L(t), R(t)
    dc = C(t+1) ^ c
    if dc != (l ^ r ^ (c & r)): bad1 += 1
    # swap symmetry
    dc_sw = l ^ r ^ (c & l)
    if (dc ^ dc_sw) != (c & (l ^ r)): bad2 += 1
    if c == 0:
        n_c0 += 1
        if dc != (l ^ r): bad3 += 1
    else:
        n_c1 += 1
        if dc != l: bad4 += 1
        # equivalent form: c_{t+1} = NOT l  when c_t = 1
print(f"V1 Delta c = l^r^(c&r)                     : {bad1} violations in {T}")
print(f"V2 swap difference = c&(l^r)               : {bad2} violations")
print(f"V3 c=0 => Delta c = l^r                    : {bad3} violations ({n_c0} cases)")
print(f"V4 c=1 => Delta c = l  (c_next = NOT l)    : {bad4} violations ({n_c1} cases)")
print(f"   split: c=0 in {n_c0}, c=1 in {n_c1}  ({n_c1/(n_c0+n_c1):.4f} black)")

print("\nMeasured onset-period pairs vs the integer bound T+P >= floor(D/2)+1:")
meas = [(32, 36, 8), (64, 91, 8), (128, 171, 8), (256, 319, 8), (512, 654, 16)]
for D, TD, PD in meas:
    lb = D // 2 + 1
    print(f"  D={D:4d}  T+P={TD+PD:4d}  bound floor(D/2)+1={lb:4d}  ok={TD+PD>=lb}"
          f"   (T+P>D ? {TD+PD > D})")
print("\nNOTE: the bound constrains T+P, NOT T alone. A large P satisfies it with small T,")
print("and 'lower bound < D' does NOT imply 'T+P < D' -- that inference was my error.")