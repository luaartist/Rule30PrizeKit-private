#!/usr/bin/env python3
"""residual.py -- verify the degree-2 residual and pursue the linearisation it implies.

Identity under test (reported, 0 violations in 19999):
    c_{t+1} = x_t(-1) ^ c_t ^ x_t(1) ^ (c_t & x_t(1))

Derivation:  p|q = p ^ q ^ (p&q)  =>  c_{t+1} = L ^ (C|R) = L ^ C ^ R ^ (C&R).  Exact, not empirical.

Consequence 1 (difference form):   c_{t+1} ^ c_t = L_t ^ R_t ^ eps_t ,   eps_t = c_t & x_t(1)
Consequence 2 (forcing form):      the LINEAR part is Rule 150; eps is the only nonlinear source.
Consequence 3: every eps_s reaches c_t with Rule-150 Green coefficient [x^0](1+x+x^2)^{t-s} mod 2.
"""
import math

T, W = 2000, 2000
cur = [0]*(2*W+1); cur[W] = 1
C = []
for _ in range(T+1):
    C.append(cur[W])
    nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        l = cur[x-1] if x else 0
        c = cur[x]
        r = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = l ^ (1 if (c or r) else 0)
    cur = nxt

# rebuild with the residual identity, having stored L,R
cur = [0]*(2*W+1); cur[W] = 1
L = []; Rr = []; eps = []
for t in range(T+1):
    l = cur[W-1]; c = cur[W]; r = cur[W+1]
    L.append(l); Rr.append(r); eps.append(c & r)
    nxt = [0]*(2*W+1)
    for x in range(2*W+1):
        a = cur[x-1] if x else 0
        b = cur[x]
        d = cur[x+1] if x+1 < 2*W+1 else 0
        nxt[x] = a ^ (1 if (b or d) else 0)
    cur = nxt

bad = 0
for t in range(T):
    if C[t+1] != (L[t] ^ C[t] ^ Rr[t] ^ eps[t]): bad += 1
print(f"R1 residual identity c_t+1 = L ^ c ^ R ^ (c&R): {bad} violations in {T}")

d = 0
for t in range(T):
    if (C[t+1] ^ C[t]) != (L[t] ^ Rr[t] ^ eps[t]): d += 1
print(f"R2 difference form c_t+1 ^ c_t = L ^ R ^ eps: {d} violations in {T}")

dens = sum(eps) / len(eps)
print(f"R3 eps density (c_t & x_t(1)) = {dens:.6f}   reported 0.253013")

# R4: Rule-150 Green coefficient [x^0](1+x+x^2)^m mod 2
def green(m):
    """coefficient of x^0 in (1+x+x^2)^m mod 2"""
    poly = [1]
    for _ in range(m):
        new = [0]*(len(poly)+2)
        for i, v in enumerate(poly):
            if v:
                new[i] ^= 1; new[i+1] ^= 1; new[i+2] ^= 1
        # trim to local window: we only need coeff of x^0 of T^m, keep low degrees
        poly = new[:3]
    return poly[0]
g = [green(m) for m in range(40)]
print(f"R4 Rule-150 Green coeff [x^0](1+x+x^2)^m for m=0..39: {''.join(map(str,g))}")
print(f"   all 1? {all(x==1 for x in g)}   => every eps_s reaches c_t with coefficient 1")

# R5: check the telescoping consequence  c_t = R150(base) ^ (number of eps so far mod 2)
#     Under decay-free coefficient 1 the forcing sum is just parity of past eps.
base = [0]*(2*W+1); base[W] = 1
R150 = []
for _ in range(T+1):
    R150.append(base[W])
    nb = [0]*(2*W+1)
    for x in range(2*W+1):
        a = base[x-1] if x else 0
        b = base[x]
        d = base[x+1] if x+1 < 2*W+1 else 0
        nb[x] = a ^ b ^ d
    base = nb
par = 0; dev = 0
for t in range(T+1):
    if C[t] != (R150[t] ^ (par & 1)): dev += 1
    if t < T: par += eps[t]
print(f"R5 c_t = R150_t ^ (parity of eps_0..eps_t-1): {dev} deviations in {T+1}")
