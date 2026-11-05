#!/usr/bin/env python3
"""
audit_connection.py -- do the two occurrence predicates coincide?

REPOSITORY OBJECTS (source, not prose):

  FinSupp (L)      := exists W, forall k, W < k -> L k = false        Rule30ZeroBoundary:168
  u R s            := drv altCol R (2*s + 1) 1                        Rule30PeriodTwoSideways:280
  Psi R            := Theta (fun s => ! u R s)                         ...Sideways:283
  CQ01Empty        := not (FinSupp (Psi empty))                        ...Sideways:463

  recon a 0 t      = false                                            Rule30ZeroBoundary:507
  recon a 1 t      = a t
  recon a (k+2) t  = xor (recon a (k+1) (t+1)) (recon a (k+1) t || recon a k t)

  RowZeroFinite a W := forall k, W < k -> recon a k 0 = false         Local010Forcing:116
  Occurs010 a K     := recon a (K+1) 1 = false
                     AND recon a (K+2) 1 = true
                     AND recon a (K+3) 1 = false                      Local010Forcing:120
  Unbounded010 a    := forall W, exists K, W <= K AND Occurs010 a K   Local010Forcing:124

  aAnd c t          := c t && c (t+1)                                 CandidateBridge:29
  Occ a K           := a K = false AND a (K+1) = true AND a (K+2) = false   CandidateBridge:34
  Occ0110 c K       := c K = false AND c (K+1) = true
                     AND c (K+2) = true AND c (K+3) = false          CandidateBridge:38

COORDINATES, stated once so they cannot drift:
  * Occurs010 a K  reads depths K+1, K+2, K+3 at FIXED TIME 1.
  * Occ a K        reads INDICES K, K+1, K+2 of the sequence a (which is indexed by time).
  These are different slices AND different index windows. Whether they coincide for a
  particular a is a question, not a definition.
"""

import itertools

N = 400
off = N
row = 1 << off
centre = []
for _ in range(N):
    centre.append((row >> off) & 1)
    row = (row << 1) ^ (row | (row >> 1))

aAnd = [1 if (centre[t] == 1 and centre[t + 1] == 1) else 0 for t in range(N - 1)]
aNand = [0 if (centre[t] == 1 and centre[t + 1] == 1) else 1 for t in range(N - 1)]


def recon(a, k, t, memo={}):
    key = (id(a), k, t)
    if key in memo:
        return memo[key]
    if k == 0:
        v = 0
    elif k == 1:
        v = a[t]
    else:
        v = recon(a, k - 1, t + 1) ^ (1 if (recon(a, k - 1, t) or recon(a, k - 2, t)) else 0)
    memo[key] = v
    return v


def occ_seq(a, K):
    """CandidateBridge.Occ : indices K,K+1,K+2 of the sequence a."""
    return a[K] == 0 and a[K + 1] == 1 and a[K + 2] == 0


def occurs010(a, K):
    """Local010Forcing.Occurs010 : recon a (K+1) 1, (K+2) 1, (K+3) 1."""
    return (recon(a, K + 1, 1) == 0 and recon(a, K + 2, 1) == 1
            and recon(a, K + 3, 1) == 0)


print("== does Occ a K coincide with Occurs010 a K ? ==")
for name, a in (("aAnd c", aAnd), ("aNand c", aNand)):
    LIM = 120
    A = {K for K in range(LIM) if occ_seq(a, K)}
    B = {K for K in range(LIM) if occurs010(a, K)}
    print(f"  {name}: |Occ| = {len(A)}   |Occurs010| = {len(B)}   "
          f"identical sets? {A == B}")
    if A != B:
        onlyA = sorted(A - B)[:4]
        onlyB = sorted(B - A)[:4]
        print(f"    in Occ only      : {onlyA}")
        print(f"    in Occurs010 only: {onlyB}")
        if onlyA:
            K = onlyA[0]
            print(f"    first separator K={K}: a[{K}:{K+3}]={a[K:K+3]} "
                  f"(so Occ holds), but recon a [{K+1},{K+3}] at time 1 = "
                  f"{[recon(a,k,1) for k in (K+1,K+2,K+3)]} (so Occurs010 fails)")
print()

print("== time-1 row vs depth-1 (the driver itself) ==")
r1 = [recon(aAnd, k, 1) for k in range(0, 60)]
d1 = [recon(aAnd, 1, t) for t in range(0, 60)]
print(f"  recon aAnd k 1  (depth varies, time 1): {''.join(map(str, r1[:36]))}")
print(f"  recon aAnd 1 t  (time varies, depth 1): {''.join(map(str, d1[:36]))}")
print(f"  these are the same sequence? {r1 == d1}")
print()

print("== what actually equals a? ==")
print(f"  recon a 1 t == a t  for aAnd : {all(recon(aAnd,1,t)==aAnd[t] for t in range(50))}")
print(f"  recon a k 1 == a k  for aAnd : {all(recon(aAnd,k,1)==aAnd[k] for k in range(1,50))}")
print()

print("== 0110 count in centre vs 010 count in the two candidate rows ==")
occ0110 = [K for K in range(len(centre) - 3)
           if centre[K] == 0 and centre[K+1] == 1 and centre[K+2] == 1 and centre[K+3] == 0]
print(f"  0110 in centre c            : {len(occ0110)}")
print(f"  010 in aAnd (Occ)           : {len([K for K in range(120) if occ_seq(aAnd,K)])} (first 120)")
print(f"  010 in recon aAnd . 1       : {len([K for K in range(120) if occurs010(aAnd,K)])} (first 120)")
print(f"  010 in centre c itself      : "
      f"{len([K for K in range(len(centre)-2) if centre[K]==0 and centre[K+1]==1 and centre[K+2]==0])}")