#!/usr/bin/env python3
"""
bridge_check.py -- exact correspondence between 010 in the driver `a` and a pattern in the
Rule 30 centre column.

The repository's effective driver (Rule30DrivenLeft.cell_eq_L_effective:254) is

    a t = center (T + t) && center (T + t + 1)          <-- AND, not NAND

Write c_t = center t. Then a_t = c_t AND c_{t+1}.  Claim:

    010 in a at K     <=>     c has 0110 at K

Proof (by cases, no search):
    a(K)   = 0  <=>  not(c_K and c_{K+1})
    a(K+1) = 1  =>   c_{K+1} = 1 and c_{K+2} = 1
    a(K+2) = 0  <=>  not(c_{K+2} and c_{K+3})
    with c_{K+1}=c_{K+2}=1 : a(K) = c_K, a(K+2) = c_{K+3}
    so a = 010  <=>  (c_K, c_{K+1}, c_{K+2}, c_{K+3}) = (0,1,1,0)

An earlier script of mine used the NEGATION of this driver and reported "a contains no 010".
That is true for NAND and false for the driver the repository actually uses. Both are
reported below so the discrepancy cannot be mistaken for a discovery.
"""

import collections

N = 400
off = N
row = 1 << off
centre = []
for _ in range(N):
    centre.append((row >> off) & 1)
    row = (row << 1) ^ (row | (row >> 1))

a_AND = [1 if (centre[t] == 1 and centre[t + 1] == 1) else 0 for t in range(N - 1)]
a_NAND = [0 if (centre[t] == 1 and centre[t + 1] == 1) else 1 for t in range(N - 1)]

def occ010(a):
    return [K for K in range(len(a) - 2)
            if a[K] == 0 and a[K + 1] == 1 and a[K + 2] == 0]

def occ0110(c):
    return [K for K in range(len(c) - 3)
            if c[K] == 0 and c[K + 1] == 1 and c[K + 2] == 1 and c[K + 3] == 0]

p_a_and = occ010(a_AND)
p_a_nand = occ010(a_NAND)
p_c = occ0110(centre)

print(f"centre length                        : {N}")
print(f"010 occurrences in a = AND(c_t,c_t+1) : {len(p_a_and)}")
print(f"010 occurrences in a = NAND(...)      : {len(p_a_nand)}")
print(f"0110 occurrences in centre column     : {len(p_c)}")
print()
print(f"POSITIONS MATCH (AND-driver vs 0110)  : {p_a_and == p_c}")
print()
if p_a_and:
    K = p_a_and[0]
    print(f"first witness K = {K}:")
    print(f"  centre[{K}:{K+4}] = {centre[K:K+4]}   (expect [0,1,1,0])")
    print(f"  a_AND[{K}:{K+3}]  = {a_AND[K:K+3]}    (expect [0,1,0])")
print()
print("3-gram census of the AND driver:",
      dict(collections.Counter(tuple(a_AND[K:K + 3]) for K in range(len(a_AND) - 2))))
print()
print("smallest counterexample to any claim of the form 'a has no 010':")
if p_a_and:
    K = p_a_and[0]
    print(f"  K={K}, centre[{K}:{K+4}]={centre[K:K+4]}, a[{K}:{K+3}]={a_AND[K:K+3]}")
else:
    print("  none in this prefix")