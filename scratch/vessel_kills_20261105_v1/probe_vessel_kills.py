#!/usr/bin/env python3
"""
probe_vessel_kills.py -- executes the cheap kill checks from
notes/rule30-lie-vessel-proposal.md sections 5 and 6.

Outputs are evidence about the PROPOSED VESSEL, not about CQ01Empty.
Nothing here touches the 010 / Unbounded010 obligation.

Kills tested:
  K1 field mismatch        -- structural, reported only
  K2 no point symmetry     -- computed: mirror / complement / both -> rule numbers
  K3 nonlinearity+dims     -- computed: 2^n vs the Lie dimensions the proposal cites
  K4 dimension bookkeeping -- computed: 248 split, 27x27, 27x27bar
  K6 trinification         -- decisive test: cyclic Z3-colouring requires every
                              F-orbit length to be divisible by 3. Enumerate rings.
"""

from itertools import product

# ---------- K2: point symmetries of Rule 30 ----------
def rule_from_table(t):
    """t: dict (l,c,r) -> 0/1 ; returns elementary CA rule number."""
    n = 0
    for l, c, r in product([0, 1], repeat=3):
        idx = 4 * l + 2 * c + r
        n |= (t[(l, c, r)] & 1) << idx
    return n

def rule_table(num):
    return {(l, c, r): (num >> (4 * l + 2 * c + r)) & 1
            for l, c, r in product([0, 1], repeat=3)}

def mirror(t):     return {(l, c, r): t[(r, c, l)] for l, c, r in product([0, 1], repeat=3)}
def complement(t): return {(l, c, r): 1 - t[(1 - l, 1 - c, 1 - r)] for l, c, r in product([0, 1], repeat=3)}

r30 = rule_table(30)
print("== K2. point symmetries of Rule 30 ==")
print("  rule 30 table :", {k: v for k, v in sorted(r30.items())})
print("  mirror        -> Rule", rule_from_table(mirror(r30)))
print("  complement    -> Rule", rule_from_table(complement(r30)))
print("  both          -> Rule", rule_from_table(mirror(complement(r30))))
print("  identity?     mirror==30:", rule_from_table(mirror(r30)) == 30,
      " complement==30:", rule_from_table(complement(r30)) == 30)
print()

# ---------- K3/K4: dimension arithmetic ----------
print("== K3. is any Lie dimension a power of 2? (Koopman space is 2^n) ==")
targets = {"27 (E6 fund)": 27, "78 (E6 adj)": 78, "248 (E8 adj)": 248,
           "729 (=27^2=9^3=3^6)": 729, "19683 (=27^3)": 19683}
pow2 = {2 ** n: n for n in range(1, 40)}
for name, v in targets.items():
    print(f"  {name:22s} = {v:6d}  power of 2: {v in pow2}"
          f"   log2 = {v.bit_length()-1} bits, 2^floor={2**(v.bit_length()-1)}")
print("  => no cited dimension is 2^n, so no V can BE the n-window state space.")
print()

print("== K4. dimension bookkeeping ==")
print("  248 = 78 + 8 + 81 + 81 :", 78 + 8 + 81 + 81 == 248)
print("  27 x 27 : dim =", 27 * 27, " = 27 + 351 + 351 :", 27 + 351 + 351 == 729)
print("  27 x 27bar : dim =", 27 * 27, " = 1 + 78 + 650 :", 1 + 78 + 650 == 729)
print("  so 729 DOES arise as 27^2 -- but 729 = 3^6 is not 2^n (see K3).")
print()

# ---------- K6: cyclic Z3-colouring of Rule 30 on rings ----------
def step_ring(x, L):
    y = 0
    for i in range(L):
        l = (x >> ((i - 1) % L)) & 1
        c = (x >> i) & 1
        r = (x >> ((i + 1) % L)) & 1
        y |= (l ^ (c | r)) << i
    return y

def cycle_lengths(L):
    """functional graph of F on {0,1}^L; return list of cycle lengths."""
    N = 1 << L
    seen = [-1] * N
    cyc = []
    for s in range(N):
        if seen[s] != -1:
            continue
        path = []
        x = s
        while seen[x] == -1:
            seen[x] = len(path)
            path.append(x)
            x = step_ring(x, L)
        if seen[x] < len(path) and seen[x] >= 0 and x in path:
            i = path.index(x)
            cyc.append(len(path) - i)
    return cyc

print("== K6. trinification test: does a cyclic Z3 action on colours exist? ==")
print("   A colouring c with c(F x) = c(x)+1 (mod 3) forces every F-orbit length")
print("   to be divisible by 3. So: one orbit of length not divisible by 3 kills it.")
print()
print(f"  {'L':>3} {'2^L':>6} {'cycles':>7} {'min':>4} {'max':>4}  {'lengths not div by 3':>22}  verdict")
allbad = {}
for L in range(3, 15):
    cs = cycle_lengths(L)
    bad = sorted({c for c in cs if c % 3 != 0})
    allbad[L] = bad
    v = "KILLED" if bad else "survives"
    print(f"  {L:3d} {1<<L:6d} {len(cs):7d} {min(cs) if cs else 0:4d} "
          f"{max(cs) if cs else 0:4d}  {str(bad)[:22]:>22}  {v}")

print()
print("  summary: every ring length 3..14 has an orbit whose length is not a multiple of 3,")
print("  so no cyclic Z3 colouring c(F x) = c(x)+1 exists at any of these lengths.")