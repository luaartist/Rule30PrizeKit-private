#!/usr/bin/env python3
"""parity.py -- verify the degree-3 / affine-in-three-parities structure of the 010 label.
Enumerates all 32 five-cell neighbourhoods, applies Rule 30 exactly, and checks:
  P1  oracle reproducibility        P2  parity identity (b^d)+(a^b)-c > 3/2
  P3  affine sign separation count  P4  quadratic sign separation count
  P5  ANF coefficients
"""
import itertools

def rule(l, c, r): return l ^ (1 if (c or r) else 0)
pat = []
for a, b, c, d, e in itertools.product([0, 1], repeat=5):
    c1 = rule(b, c, d)                 # x_{t+1}(0)
    cm1 = rule(a, b, c)                # x_{t+1}(-1)
    cp1 = rule(c, d, e)                # x_{t+1}(1)
    c2 = rule(cm1, c1, cp1)            # x_{t+2}(0)
    Y = int(c == 0 and c1 == 1 and c2 == 0)
    ora = int(c == 0 and a == d and b == 1 - a)
    par = int((b ^ d) + (a ^ b) - c > 1.5)
    pat.append((a, b, c, d, e, Y, ora, par))

# P1 oracle
bad = [p for p in pat if p[5] != p[6]]
print(f"P1  oracle mismatches over 32 neighbourhoods: {len(bad)}")

# P2 parity identity
bad = [p for p in pat if p[5] != p[7]]
print(f"P2  parity identity (b^d)+(a^b)-c > 3/2 mismatches: {len(bad)}")

# P3 affine sign separation over the FOUR relevant bits (a,b,c,d)
pts = [(a, b, c, d) for a, b, c, d, e, Y, ora, par in pat if e == 0]
lab = {(a, b, c, d): Y for a, b, c, d, e, Y, ora, par in pat}
def affine_best(pts, lab, dim, quad=False):
    """exhaustive over small integer weights on the given monomials"""
    monos = []
    if not quad:
        monos = [lambda v, i=i: v[i] for i in range(dim)] + [lambda v: 1]
    else:
        monos = [lambda v: 1]
        monos += [lambda v, i=i: v[i] for i in range(dim)]
        monos += [lambda v, i=i, j=j: v[i]*v[j] for i in range(dim) for j in range(i, dim)]
    best = 0
    rng = range(-2, 3)
    if len(monos) > 8:
        return None
    for ws in itertools.product(rng, repeat=len(monos)):
        if all(w == 0 for w in ws): continue
        sc = [sum(w*m(v) for w, m in zip(ws, monos)) for v in pts]
        for thr_half in (-1, -0.5, 0):
            ok = 0
            for v, s in zip(pts, sc):
                pred = 1 if s + thr_half > 0 else 0
                ok += (pred == lab[v])
            p1ok = sum(1 for v, s in zip(pts, sc) if lab[v] == 1 and s + thr_half > 0)
            nok = sum(1 for v, s in zip(pts, sc) if lab[v] == 0 and s + thr_half <= 0)
            best = max(best, p1ok + nok)
    return best
u4 = sorted({(a, b, c, d) for a, b, c, d in [p[:4] for p in pat]})
npos = sum(lab[v] for v in u4)
print(f"P3  four-bit cube: {len(u4)} patterns, {npos} positive")
print(f"    affine (raw bits)  best correct = {affine_best(u4, lab, 4, quad=False)}/16")
print(f"    quadratic          best correct = {affine_best(u4, lab, 4, quad=True)}/16")

# P5 ANF over a,b,c,d
def anf(f, n):
    tab = [f(v) for v in itertools.product([0, 1], repeat=n)]
    mono = tab[:]
    res = {}
    for i in range(2 ** n):
        if mono[i]:
            res[i] = 1
            for j in range(2 ** n):
                if (j & i) == i: mono[j] ^= 1
    terms = []
    for m in sorted(res):
        s = "".join(f"{'abcd'[k]}" for k in range(n) if m >> k & 1)
        terms.append(s if s else "1")
    return terms
terms = anf(lambda v: lab[v], 4)
print(f"P5  ANF terms: {terms}")
print(f"    degree = {max((len(t) for t in terms if t != '1'), default=0)}")