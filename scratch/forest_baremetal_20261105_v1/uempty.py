#!/usr/bin/env python3
"""uempty.py -- reconstruct u_empty from the in-repo trace definition, then answer bounded questions.

From scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean:
    emptyCol1Trace308 := traceCol1 altCol 0 308 (altCol 0 :: buildRow empty 1 309)
    u_empty_eq_trace_getD {s} (hs : s <= 153) : u empty s = emptyCol1Trace308.getD (2*s+1) false
    traceCol1 c t k row = row.getD 1 false :: traceCol1 c (t+1) k (stepRow (c (t+1)) row)
    stepRow cNext row   = cNext :: stepTail row          (stepTail = rule across triples)
    buildRow f p n      = [f p, ..., f (p+n-1)]

altCol and empty are upstream (not in scratch/). But the value at s=0 FORCES the convention:
row_0 = [altCol 0] ++ [false]*309 , so index-1 at t=1 is rule(altCol 0, false, false) = altCol 0,
and u_empty 0 = trace[1] = altCol 0.  Known: u_empty(0..2) = (1,0,0), so altCol 0 = true.
=> altCol t = (t even).  That is the only free choice; everything else is the given recursion.
"""
T = 308
row = [True] + [False]*309
trace = []
for t in range(T + 1):
    trace.append(row[1] if len(row) > 1 else False)
    if len(row) < 3: break
    nxt = [False] + [row[i] ^ (1 if (row[i+1] or row[i+2]) else 0) for i in range(len(row) - 2)]
    # left boundary c (t+1) = altCol (t+1) = ((t+1) even)
    nxt[0] = ((t + 1) % 2 == 0)
    row = nxt

u = [trace[2*s + 1] if 2*s + 1 < len(trace) else None for s in range(154)]
u = [bool(v) for v in u]
print(f"reconstructed {len(u)} values of u_empty from the trace")
print(f"u(0..2)  = {u[0:3]}    expected [True, False, False]  -> {'MATCH' if u[0:3]==[True,False,False] else 'MISMATCH'}")
print(f"u(146)   = {u[146]}      expected True (upstream u_empty_146) -> "
      f"{'MATCH' if u[146] else 'MISMATCH'}")
s = ''.join('1' if v else '0' for v in u)
print(f"u_empty  = {s}")

# ---- bounded questions -----------------------------------------------------
print("\nB1  smallest period over the known range (0..153):")
def per(seq, cap=80):
    n = len(seq)
    for p in range(1, cap + 1):
        if all(seq[i] == seq[i+p] for i in range(n - p)): return p
    return None
print(f"    none found up to 80" if per(u) is None else f"    period {per(u)}")

print("B2  factor complexity p(n) (Morse-Hedlund: bounded <=> eventually periodic):")
for n in range(1, 13):
    f = len({tuple(u[i:i+n]) for i in range(len(u) - n + 1)})
    print(f"    n={n:2d}  p(n)={f:3d}   (periodic would force p(n) bounded)")

print("B3  black-cell gap census (positions s with u(s)=True):")
pos = [i for i, v in enumerate(u) if v]
gaps = [pos[i+1] - pos[i] for i in range(len(pos)-1)]
print(f"    {len(pos)} black cells in 0..153; first ten positions {pos[:10]}")
print(f"    gaps: {gaps}")
print(f"    gaps in {{3,5}}: {sum(1 for g in gaps if g in (3,5))}/{len(gaps)}")
after = [g for i, g in enumerate(gaps) if pos[i] >= 146]
print(f"    gaps starting at position >= 146: {after}")

print("B4  does any suffix repeat with a short period within the range?")
for p in (2, 3, 4, 5, 6, 8, 12, 16):
    ok = all(u[i] == u[i+p] for i in range(len(u) - p))
    print(f"    full-range period {p:2d}: {ok}")