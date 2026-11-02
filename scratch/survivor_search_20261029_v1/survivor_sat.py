#!/usr/bin/env python3
"""Inverse search: construct a long-lived Branch-A survivor with SAT.

Encodes EXACTLY the Lean predicate (Rule30DeltaSliceCertificateChecker.lean):
  carrier a : Nat -> Bool, first-one index n >= 2, a_i = false for i < n,
  a_n = true, a_{n+1} = false, Golden-Mean (no adjacent ones),
  and for stages s = 0..S-1:  reconLeft a (M+s) (s+0) = true  and
                              reconLeft a (M+s) (s+1) = true,   M = 2n + Delta.
reconLeft (Lean def):
  d=0: r even          d=1: r even -> true else not a(r/2)
  d+2: (reconLeft (d+1) (r+1)) xor ((reconLeft (d+1) r) or (reconLeft d r))
SAT => a finite-depth survivor exists for that (Delta, n, S) (a prefix of a
possible infinite survivor). UNSAT => no carrier survives S stages.
Finite S only; this is a search tool, not a proof about all stages.
"""
import sys, json, time
from pysat.solvers import Cadical153


def recon_ref(a, d, r, memo):
    k = (d, r)
    if k in memo:
        return memo[k]
    if d == 0:
        v = (r % 2 == 0)
    elif d == 1:
        v = True if r % 2 == 0 else (not a(r // 2))
    else:
        v = recon_ref(a, d - 1, r + 1, memo) ^ (recon_ref(a, d - 1, r, memo) or recon_ref(a, d - 2, r, memo))
    memo[k] = v
    return v


class Enc:
    def __init__(self, n):
        self.n = n
        self.nv = 0
        self.clauses = []
        self.avar = {}
        self.gate = {}
        self.T = self.new()
        self.clauses.append([self.T])

    def new(self):
        self.nv += 1
        return self.nv

    def a(self, i):
        if i < self.n:
            return -self.T  # false
        if i not in self.avar:
            self.avar[i] = self.new()
        return self.avar[i]

    def const(self, b):
        return self.T if b else -self.T

    def or2(self, x, y):
        z = self.new()
        self.clauses += [[-x, z], [-y, z], [x, y, -z]]
        return z

    def xor2(self, x, y):
        z = self.new()
        self.clauses += [[-x, -y, -z], [x, y, -z], [x, -y, z], [-x, y, z]]
        return z

    def recon(self, d, r):
        k = (d, r)
        if k in self.gate:
            return self.gate[k]
        if d >= 1 and d + r <= 2 * self.n + 1:       # proved lead-zero region
            g = self.const(d % 2 == 1)
        elif d == 0:
            g = self.const(r % 2 == 0)
        elif d == 1:
            g = self.T if r % 2 == 0 else -self.a(r // 2)
        else:
            p = self.recon(d - 1, r + 1)
            q = self.recon(d - 1, r)
            rr = self.recon(d - 2, r)
            g = self.xor2(p, self.or2(q, rr))
        self.gate[k] = g
        return g


def build(delta, n, S):
    e = Enc(n)
    M = 2 * n + delta
    e.clauses.append([e.a(n)])
    e.clauses.append([-e.a(n + 1)])
    for s in range(S):
        for j in (0, 1):
            e.clauses.append([e.recon(M + s, s + j)])
    hi = max(e.avar) if e.avar else n
    for i in range(n, hi + 2):
        e.clauses.append([-e.a(i), -e.a(i + 1)])
    return e


def solve(delta, n, S, want_model=False):
    e = build(delta, n, S)
    sol = Cadical153(bootstrap_with=e.clauses)
    ok = sol.solve()
    model = None
    if ok and want_model:
        m = set(x for x in sol.get_model() if x > 0)
        hi = max(e.avar)
        model = [1 if (i >= n and e.avar.get(i) in m) else 0 for i in range(0, hi + 2)]
    stats = dict(vars=e.nv, clauses=len(e.clauses))
    sol.delete()
    return ok, model, stats


def max_survival(delta, n, Smax):
    """Largest S in [0,Smax] with SAT (monotone: SAT(S) => SAT(S-1))."""
    lo, hi = 0, Smax
    if solve(delta, n, Smax)[0]:
        return Smax
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if solve(delta, n, mid)[0]:
            lo = mid
        else:
            hi = mid - 1
    return lo


def selftest():
    # model check: any SAT model must pass the direct reference predicate
    import random
    bad = 0
    for delta, n, S in [(5, 2, 3), (5, 3, 4), (6, 2, 2), (7, 4, 4), (8, 5, 5), (9, 2, 5), (11, 3, 6)]:
        ok, model, _ = solve(delta, n, S, want_model=True)
        if ok:
            a = lambda i: bool(model[i]) if i < len(model) else False
            memo = {}
            M = 2 * n + delta
            for s in range(S):
                for j in (0, 1):
                    if not recon_ref(a, M + s, s + j, memo):
                        bad += 1
            assert all(model[i] == 0 for i in range(n)) and model[n] == 1 and model[n + 1] == 0
            assert all(not (model[i] and model[i + 1]) for i in range(len(model) - 1))
    print("selftest model violations:", bad)
    return bad == 0


if __name__ == "__main__":
    if sys.argv[1:] == ["selftest"]:
        sys.exit(0 if selftest() else 1)
