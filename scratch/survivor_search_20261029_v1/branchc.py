#!/usr/bin/env python3
"""Branch C survivor search (scratch, not Lean-checked).

Branch C (Rule30BitCollapseTransfer.lean ~L14737): normalized carrier b, b0=0, and
b alternates 0,1,0,1,... (b_i = i%2) up to the first separator k0 (even, >=4, k0 < M/2)
where b_k0 = 0 and b_{k0+1} = 0.  Tail after k0+1 is free but Golden-Mean (no adjacent 1s).
Survival predicate identical to Branch A (Lean reconLeft, no lead-zero shortcut):
   stage s holds iff reconLeft b (M+s) s  and  reconLeft b (M+s) (s+1)   (both true)
Search variable: alignment M (any M > 2*k0) and k0.  Max S such that SAT.
"""
import sys, json, time
from multiprocessing import Pool
from pysat.solvers import Cadical153


class Enc:
    def __init__(self, k0):
        self.k0 = k0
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
        if i <= self.k0 + 1:
            if i < self.k0:
                return self.T if i % 2 == 1 else -self.T
            return -self.T  # a_k0 = a_{k0+1} = 0
        if i not in self.avar:
            self.avar[i] = self.new()
        return self.avar[i]

    def or2(self, x, y):
        T = self.T
        if x == T or y == T:
            return T
        if x == -T:
            return y
        if y == -T:
            return x
        z = self.new()
        self.clauses += [[-x, z], [-y, z], [x, y, -z]]
        return z

    def xor2(self, x, y):
        T = self.T
        if x == -T:
            return y
        if y == -T:
            return x
        if x == T:
            return -y
        if y == T:
            return -x
        z = self.new()
        self.clauses += [[-x, -y, -z], [x, y, -z], [x, -y, z], [-x, y, z]]
        return z

    def recon(self, d, r):
        k = (d, r)
        if k in self.gate:
            return self.gate[k]
        if d == 0:
            g = self.T if r % 2 == 0 else -self.T
        elif d == 1:
            g = self.T if r % 2 == 0 else -self.a(r // 2)
        else:
            g = self.xor2(self.recon(d - 1, r + 1),
                          self.or2(self.recon(d - 1, r), self.recon(d - 2, r)))
        self.gate[k] = g
        return g


def solve(M, k0, S):
    e = Enc(k0)
    for s in range(S):
        for j in (0, 1):
            g = e.recon(M + s, s + j)
            e.clauses.append([g])
    hi = max(e.avar) if e.avar else k0
    for i in range(k0 + 2, hi + 1):
        if i in e.avar and (i + 1) in e.avar:
            e.clauses.append([-e.avar[i], -e.avar[i + 1]])
    sol = Cadical153(bootstrap_with=e.clauses)
    ok = sol.solve()
    model = None
    if ok:
        m = set(x for x in sol.get_model() if x > 0)
        model = {i: (v in m) for i, v in e.avar.items()}
    sol.delete()
    return ok, model


def max_survival(M, k0, Smax):
    if solve(M, k0, Smax)[0]:
        return Smax
    lo, hi = 0, Smax
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if solve(M, k0, mid)[0]:
            lo = mid
        else:
            hi = mid - 1
    return lo


def job(args):
    M, k0, Smax = args
    return (M, k0, max_survival(M, k0, Smax))


def selftest():
    """SAT model must satisfy the direct recursion (independent reference)."""
    def ref(a, d, r, memo):
        k = (d, r)
        if k in memo:
            return memo[k]
        if d == 0:
            v = r % 2 == 0
        elif d == 1:
            v = True if r % 2 == 0 else (not a(r // 2))
        else:
            v = ref(a, d - 1, r + 1, memo) ^ (ref(a, d - 1, r, memo) or ref(a, d - 2, r, memo))
        memo[k] = v
        return v
    bad = 0
    for M, k0, S in [(10, 4, 1), (12, 4, 2), (14, 6, 2), (16, 4, 3), (20, 6, 2)]:
        ok, model = solve(M, k0, S)
        if ok:
            def a(i):
                if i < k0:
                    return i % 2 == 1
                if i <= k0 + 1:
                    return False
                return model.get(i, False)
            memo = {}
            for s in range(S):
                for j in (0, 1):
                    if not ref(a, M + s, s + j, memo):
                        bad += 1
    print("branchC selftest violations:", bad)
    return bad == 0


if __name__ == "__main__":
    if sys.argv[1:] == ["selftest"]:
        sys.exit(0 if selftest() else 1)
    Mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    Smax = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    jobs = []
    for M in range(9, Mmax + 1):
        for k0 in range(4, (M + 1) // 2, 2):
            if k0 < M / 2:
                jobs.append((M, k0, Smax))
    t0 = time.time()
    with Pool(8) as p:
        res = p.map(job, jobs, chunksize=1)
    out = [dict(M=m, k0=k, S=s) for m, k, s in res]
    json.dump(out, open("branchc_results.json", "w"))
    best = sorted(out, key=lambda r: -r["S"])[:15]
    print("jobs", len(out), "time %.1fs" % (time.time() - t0))
    print("deepest:", best)
    from collections import Counter
    print("S histogram:", sorted(Counter(r["S"] for r in out).items()))
