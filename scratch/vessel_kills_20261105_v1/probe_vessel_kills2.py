#!/usr/bin/env python3
"""
probe_vessel_kills2.py -- why K6 fails, and whether the degenerate case (T = id)
is even useful.

K6 found: every ring length 3..14 has an F-orbit whose length is not a multiple of 3.
Here: the reason is a single fixed point, and it kills MORE than the 3-cycle.

If c : {0,1}^L -> Z3 and c(F x) = T(c(x)) for a permutation T of Z3, then along any
F-orbit the colours follow T. Two consequences:
  * T of order 3 (a 3-cycle): orbit length must be divisible by 3.      KILLED by any orbit of length not divisible by 3.
  * T of order 2 (a transposition): c(F^2 x) = c(x), and an ODD-length orbit forces c(x) = c(F^L x) = T^L(c(x)) = T(c(x)), so c(x) must equal T(c(x)), i.e. c is constant on that orbit. Not a contradiction by itself, but combined with K6's fixed points ...

The strongest statement: the all-white configuration 0^L is a FIXED POINT of Rule 30 on every
ring (0 XOR (0 OR 0) = 0). At a fixed point x, c(x) = c(F x) = T(c(x)). So if T is nontrivial,
T(c(x)) = c(x) is impossible; hence c(x) can only be a fixed point of T.
For a 3-cycle, T has NO fixed point -> contradiction at x = 0^L immediately, for every L.
For a transposition, T fixes exactly one colour, so c(0^L) is forced to that colour; other
orbits must be even-length or monochromatic, and any orbit of odd length > 1 that is not
monochromatic is a contradiction.

Then: if T = id (the only surviving case), Phi is constant on F-orbits, so pi(Phi(state))
can only see invariants of the dynamics. Are there any non-trivial ones?
"""

from itertools import product

def step_ring(x, L):
    y = 0
    for i in range(L):
        l = (x >> ((i - 1) % L)) & 1
        c = (x >> i) & 1
        r = (x >> ((i + 1) % L)) & 1
        y |= (l ^ (c | r)) << i
    return y

print("== fixed point 0^L ==")
for L in range(3, 9):
    print(f"  L={L}: F(0) = {step_ring(0, L)}   fixed: {step_ring(0, L) == 0}")

print()
print("== T = 3-cycle: T has no fixed colour, so c(0^L) cannot satisfy c = T(c) ==")
print("  => a cyclic Z3 colouring is impossible at EVERY L, by the single state 0^L.")
print("     (This does not even use Rule 30's nonlinearity; it uses 30's 0 -> 0.)")

print()
print("== T = identity: Phi must be constant on orbits. Non-trivial invariants? ==")
print("   Testing candidate invariants: bit-sum, bit-sum mod 3, bit-sum mod 2, and")
print("   whether any of them is constant on every F-orbit.")
print()

def orbit_partition(L):
    N = 1 << L
    seen = [-1] * N
    orbits = []
    for s in range(N):
        if seen[s] != -1:
            continue
        path = []
        x = s
        while seen[x] == -1:
            seen[x] = 1
            path.append(x)
            x = step_ring(x, L)
        if x in path:
            i = path.index(x)
            # orbit reachable from s before entering the cycle
            orbits.append(path)
    return [o for o in orbits if len(o) > 1]  # ignore singleton cycles

def bitsum(x, L): return bin(x).count("1")

print(f"  {'L':>3}  {'sum constant on all orbits':>28}  {'sum mod 3':>10}  {'sum mod 2':>10}  {'non-constant orbits':>20}")
for L in range(3, 13):
    orb = orbit_partition(L)
    s_const = t_const = p_const = True
    nonconst = 0
    for o in orb:
        vals = [bitsum(x, L) for x in o]
        if len(set(vals)) > 1:
            s_const = False
            nonconst += 1
        if len({v % 3 for v in vals}) > 1:
            t_const = False
        if len({v % 2 for v in vals}) > 1:
            p_const = False
    print(f"  {L:3d}  {str(s_const):>28}  {str(t_const):>10}  {str(p_const):>10}  {nonconst:20d}")

print()
print("  Reading: bit-sum is NOT invariant on essentially every non-trivial orbit.")
print("  So a Phi constant on orbits cannot see the row-0 support, a black cell at a given")
print("  depth, or an occurrence of 010 -- exactly the observables step 5 of the proposal needs.")
print("  The T = id case survives formally and is useless.")