#!/usr/bin/env python3
"""
probe_010_return_baseline.py -- the CORRECT fair-coin baseline for 010 return gaps.

Why this exists: probe_010_door.py compared the measured return-gap distribution of
`010` against geometric(1/8) per-gap, i.e. against INDEPENDENT trials. That is the wrong
null. Overlapping word starts are dependent: `010` at K needs X[K+2]=1 and `010` at K+1
needs X[K+2]=0, so gap 1 is impossible *in a fair coin too*. The correct baseline is the
return-time distribution of the word `010` in iid fair bits.

Automaton (KMP prefix states for pattern 010):
    r=0 (nothing)   --0--> r=1        --1--> r=0
    r=1 ("0")       --0--> r=1        --1--> r=2
    r=2 ("01")      --0--> MATCH, r=1 --1--> r=0
After an occurrence, the longest proper suffix of `010` that is a prefix is "0", so the
process restarts in state r=1 having already consumed the final 0. If the next occurrence
is at gap g, the number of NEW bits consumed equals g.
"""

from fractions import Fraction

# distribution of first-match time t from state r, as dict t -> probability
def solve():
    # f[r][t] = P(first match at step t | state r);  t >= 1
    # equations: f[r][t] = sum_b (1/2) * (1 if transition matches at t=1 else f[r'][t-1])
    TMAX = 60
    f = {0: {}, 1: {}, 2: {}}
    # t = 1
    # from 0: 0->1 (no match), 1->0 (no match): no match possible
    f[0][1] = Fraction(0)
    f[1][1] = Fraction(0)
    f[2][1] = Fraction(1, 2)          # read 0 -> match
    for t in range(2, TMAX + 1):
        # from 2: 0 -> match (contributes 1/2 at t=1 only); 1 -> state 0
        f[2][t] = Fraction(1, 2) * f[0][t - 1]
        # from 1: 0 -> state 1 ; 1 -> state 2
        f[1][t] = Fraction(1, 2) * f[1][t - 1] + Fraction(1, 2) * f[2][t - 1]
        # from 0: 0 -> state 1 ; 1 -> state 0
        f[0][t] = Fraction(1, 2) * f[1][t - 1] + Fraction(1, 2) * f[0][t - 1]
    return f[1]     # after an occurrence we are in state 1

dist = solve()

print("== exact fair-coin return-gap distribution for the word 010 ==")
print("   state after an occurrence: '0' retained, so t (new bits) = gap")
print(f"  {'gap':>4} {'P(gap) exact':>16} {'decimal':>10}")
total = Fraction(0)
for g in range(1, 26):
    p = dist.get(g, Fraction(0))
    total += p
    print(f"  {g:4d} {str(p):>16} {float(p):10.6f}")
print(f"  sum 1..25 = {float(total):.8f}")
print()

mean = sum(g * float(dist.get(g, 0)) for g in range(1, 60))
print(f"  mean gap = {mean:.6f}   (expected 8 = 1/P(010) for iid bits)")
print()

print("== comparison: measured vs the CORRECT baseline (and vs the wrong one) ==")
measured = {1: 0.00000, 2: 0.25269, 3: 0.12375, 4: 0.06337, 5: 0.06231,
            6: 0.06205, 7: 0.05397, 8: 0.04785, 13: 0.02482, 21: 0.00843}
print(f"  {'gap':>4} {'measured':>10} {'correct iid':>12} {'ratio':>8}   {'wrong (7/8)^(g-1)/8':>20} {'ratio':>8}")
for g in sorted(measured):
    m = measured[g]
    c = float(dist.get(g, 0))
    w = (7/8)**(g-1) * (1/8)
    print(f"  {g:4d} {m:10.5f} {c:12.6f} {m/c if c else float('nan'):8.3f}   {w:20.6f} {m/w:8.3f}")
print()

print("== conclusion ==")
print("  The measured return gaps track the CORRECT overlapping-word baseline closely,")
print("  not the geometric baseline. So 'gap 1 absent' and 'gap 2 at 2.3x' are both")
print("  predicted by iid fair bits. Neither is Rule-30-specific structure.")
print()
print("  The Lean theorem not_occ10_succ is still correct -- and its generality, holding")
print("  for EVERY driver with no hypotheses, is exactly why it also holds for a fair coin.")
print("  It constrains the occurrence process; it does not distinguish Rule 30.")