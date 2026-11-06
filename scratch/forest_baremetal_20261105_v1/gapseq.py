#!/usr/bin/env python3
"""gapseq.py -- reduce u_empty to its {3,5} gap sequence and measure THAT object's complexity.

WHY THIS IS THE ACTION. CQ01Empty needs one of three doors:
  D1  EventuallyPeriodic (u empty)   -> support route. Now evidenced FALSE: p_hat(n)/n RISES
                                        2.67 -> 4.38, 40/40 values above n. Likely vacuous.
  D2  Q01Gap                        -> needs Rule30GateTrap (not local).
  D3  Unbounded010 of the driver    -> depth-pattern argument.
Both D1 and D2 are statements about the GAP LANGUAGE, not about u's bits. So measure the gap sequence
itself: it is a 2-symbol sequence over {3,5} after s=146. Its factor complexity decides whether the gap
language is finite-type / eventually periodic / complex.

If the gap sequence is eventually periodic -> u is a morphic image -> D1 survives.
If its complexity grows -> the gap language is the obstruction, and D1 and D2 both fail for the same reason.

Prior failure to record: my earlier run reported "period 7" from a GAP-PATTERN heuristic while my own B1
check said "no period found up to 80". The check was right and I did not read it.
"""
T, W = 700, 700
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
u = [C(2*s + 1) for s in range(341)]
print(f"u_empty horizon: {len(u)} symbols")

pos = [i for i, v in enumerate(u) if v]
gaps = [(pos[i], pos[i+1] - pos[i]) for i in range(len(pos) - 1)]
print(f"black positions: {len(pos)}; gaps computed: {len(gaps)}")

pre = [g for p, g in gaps if p < 146]
post = [(p, g) for p, g in gaps if p >= 146]
print(f"pre-onset (p<146) alphabet: {sorted(set(pre))}   counts { {g: pre.count(g) for g in sorted(set(pre))} }")
print(f"post-onset alphabet       : {sorted(set(g for _, g in post))}   "
      f"counts { {g: sum(1 for _, x in post if x == g) for g in sorted(set(g for _, g in post))} }")

# ---- the {3,5} gap sequence after onset ------------------------------------
gs = [g for _, g in post]
if set(gs) <= {3, 5}:
    s = ''.join('3' if g == 3 else '5' for g in gs)
    print(f"\ngap sequence over {{3,5}}: {s}")
    print(f"length {len(gs)}, threes {gs.count(3)}, fives {gs.count(5)}")
    print("\nG1  factor complexity of the GAP sequence (Morse-Hedlund object):")
    for n in range(1, 11):
        f = len({tuple(gs[i:i+n]) for i in range(len(gs) - n + 1)})
        print(f"    n={n:2d}  p(n)={f:3d}   ceiling 2^n={2**n:4d}   p(n)/n={f/n:.2f}")
    print("\nG2  smallest period of the gap sequence:")
    found = None
    for p in range(1, 60):
        if all(gs[i] == gs[i+p] for i in range(len(gs) - p)):
            found = p; break
    print(f"    {found if found else 'none up to 59'}")
    print("\nG3  gap-gap transition census (is it finite-type of order 1?):")
    from collections import Counter
    c = Counter(zip(gs, gs[1:]))
    print(f"    pairs seen: {dict(c)}   (all 4 of {{3,5}}^2 = finite-type order 1; fewer = restrictive)")
else:
    print("\n(alphabet after onset is not a subset of {3,5}; gap-sequence test does not apply)")