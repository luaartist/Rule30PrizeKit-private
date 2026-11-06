#!/usr/bin/env python3
"""frame.py -- verify the edge frame and derive a PROVABLE lower bound on T_D.

Frame:  D_t(d) = cell t (d - t).   Substituting p = d-(t+1) into the cell recursion gives
        D_{t+1}(d) = rule(D_t(d-2), D_t(d-1), D_t(d))          [no t on the right]
because p-1 = d-t-2, p = d-t-1, p+1 = d-t.

Left edge supplies the boundary: D_t(d) = 0 for d < 0.

Then the key structural fact:  cell(t, t) = 1 for all t >= 1  (rightmost cell of the light cone),
and cell(t, p) = 0 for p > t.  Hence  D_t(2t) = 1  and  D_t(d) = 0 for d > 2t.
So a period P at time t needs position 2(t+P) inside the window to disagree: no cycle while
2(t+P) <= D.   =>   T_D + P_D > D/2   (PROVABLE constant 0.5).
"""
T, W = 700, 700
cur = [0]*(2*W+1); cur[W] = 1
rows = []
for _ in range(T+1):
    rows.append(list(cur))
    nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0
        c = cur[x]
        r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt
cell = lambda t, p: rows[t][W + p] if -W <= p <= W else 0
D = lambda t, d: cell(t, d - t)

# V1 frame identity
bad = 0
for t in range(0, 300):
    for d in range(0, 301):
        lhs = D(t+1, d)
        rhs = (D(t, d-2) if d-2 >= 0 else 0) ^ (1 if ((D(t, d-1) if d-1 >= 0 else 0) or D(t, d)) else 0)
        if lhs != rhs: bad += 1
print(f"V1 frame identity D_(t+1)(d) = rule(D_t(d-2),D_t(d-1),D_t(d)): {bad} disagreements in 300x301")

# V2 rightmost wavefront is always black
badw = [t for t in range(1, T+1) if cell(t, t) != 1]
print(f"V2 cell(t,t) = 1 for all t in [1,{T}]: {len(badw)} failures {badw[:5]}")

# V3 nothing beyond the cone
badc = [(t, p) for t in range(0, 200) for p in range(t+1, t+40) if cell(t, p) != 0]
print(f"V3 cell(t,p) = 0 for p > t: {len(badc)} violations")

# V4 the consequence: D_t(2t)=1 and D_t(d)=0 for d>2t
bad4 = [(t, d) for t in range(1, 200) for d in range(2*t+1, 2*t+30) if D(t, d) != 0]
print(f"V4 D_t(d)=0 for d > 2t: {len(bad4)} violations;  D_t(2t)=1 for all t? "
      f"{all(D(t,2*t)==1 for t in range(1,200))}")

# V5 measure T_D, P_D and the certification ratio
def TD_PD(Dd):
    seen = {}
    t = 0
    while True:
        st = tuple(D(t, d) for d in range(Dd+1))
        if st in seen:
            return seen[st], t - seen[st]
        seen[st] = t
        t += 1
        if t > 4000: return None, None
print("\n V5  D    T_D   P_D   (T+P)/D   T+P > D/2 ?")
for Dd in (32, 64, 128, 256, 512):
    a, b = TD_PD(Dd)
    if a is None: continue
    print(f"     {Dd:4d} {a:5d} {b:5d}    {(a+b)/Dd:6.3f}      {a+b > Dd/2}")