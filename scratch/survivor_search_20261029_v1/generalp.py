#!/usr/bin/env python3
"""General-period generalization of Lean `reconLeft` (scratch, not Lean-checked).

Space-time convention (matches Lean reconLeft):  C[d](t) = cell at column -d, time t.
Rule 30:  new(x) = left xor (center or right)  =>  left(t) = new(t+1) xor (center(t) or right(t)):
    C[d](t) = C[d-1](t+1) xor ( C[d-1](t) or C[d-2](t) ),   with C[-1] := b  (column +1, the carrier)
    C[0](t) = col0[t mod P]                                 (column 0, period-P base)
    C[1](t) = col0[(t+1)%P] xor ( col0[t%P] or b(t) )
Period 2, col0 = (1,0) and mode='odd' (b nonzero only at odd times 2i+1, b(2i+1)=a_i)
is EXACTLY Lean reconLeft (R(d,r) = C[d](r)); test_parity() checks this.

Survival (direct generalization of the Lean predicate): with M = 2n+Delta,
    stage s holds  iff  C[M+s](s) = 1 and C[M+s](s+1) = 1,
carrier b: zero for t<2n+1, b(2n+1)=1, b(2n+2)=0, no two adjacent ones
(Golden-Mean).  mode 'odd' applies the grammar on the odd-time subsequence a_i = b(2i+1).
NOTE: for P != 2 this is a *defined analogue*, not something the Lean files prove
anything about.  Its meaning (light-cone edge keeps moving at speed 1) is the same.
"""
import random


# ------------------------------------------------------------------ bitwise engine
def periodic_int(col0, L):
    """int whose bit t = col0[t % P] for t<L"""
    P = len(col0)
    v = 0
    for t in range(L):
        if col0[t % P]:
            v |= 1 << t
    return v


def carrier_to_b(bits_from_n, n, mode, L):
    """bits_from_n[k] = value for k-th slot starting at first-one slot (bits_from_n[0] must be 1).
    mode 'odd': slot i -> time 2i+1 ; mode 'dense': slot i -> time i  (first-one slot index = n).
    Returns int b (bit t)."""
    b = 0
    for k, v in enumerate(bits_from_n):
        if not v:
            continue
        i = n + k
        t = 2 * i + 1 if mode == "odd" else 2 * n + 1 + k  # dense: first one at time 2n+1
        if t < L:
            b |= 1 << t
    return b


def columns(col0, b, L, D):
    """list C[0..D] of ints (bit t valid while t + d <= L)."""
    c0 = periodic_int(col0, L + 2)
    C = [c0]
    C.append((c0 >> 1) ^ (c0 | b))
    for d in range(2, D + 1):
        C.append((C[d - 1] >> 1) ^ (C[d - 1] | C[d - 2]))
    return C


def survival(col0, n, delta, b, Smax):
    """number of consecutive stages s=0.. holding (<=Smax). b as int."""
    M = 2 * n + delta
    L = M + 2 * Smax + 4
    C = columns(col0, b, L, M + Smax)
    s = 0
    while s < Smax:
        c = C[M + s]
        if (c >> s) & 1 and (c >> (s + 1)) & 1:
            s += 1
        else:
            break
    return s


# ------------------------------------------------------------------ SAT encoding
from pysat.solvers import Cadical153


class GEnc:
    def __init__(self, col0, n, mode):
        self.col0, self.P, self.n, self.mode = col0, len(col0), n, mode
        self.nv = 0
        self.clauses = []
        self.T = self.new()
        self.clauses.append([self.T])
        self.bvar = {}
        self.gate = {}
        self.meta = {}  # gate var -> (d,r)

    def new(self):
        self.nv += 1
        return self.nv

    def const(self, v):
        return self.T if v else -self.T

    def isc(self, x):
        return x == self.T or x == -self.T

    def or2(self, x, y):
        if x == self.T or y == self.T:
            return self.T
        if x == -self.T:
            return y
        if y == -self.T:
            return x
        z = self.new()
        self.clauses += [[-x, z], [-y, z], [x, y, -z]]
        return z

    def xor2(self, x, y):
        if x == -self.T:
            return y
        if y == -self.T:
            return x
        if x == self.T:
            return -y
        if y == self.T:
            return -x
        z = self.new()
        self.clauses += [[-x, -y, -z], [x, y, -z], [x, -y, z], [-x, y, z]]
        return z

    def b(self, t):
        n = self.n
        if t < 2 * n + 1:
            return -self.T
        if t == 2 * n + 1:
            return self.T
        if t == 2 * n + 2:
            return -self.T
        if self.mode == "odd" and t % 2 == 0:
            return -self.T
        if t not in self.bvar:
            self.bvar[t] = self.new()
        return self.bvar[t]

    def c0(self, t):
        return self.const(self.col0[t % self.P])

    def C(self, d, r):
        k = (d, r)
        if k in self.gate:
            return self.gate[k]
        if d == 0:
            g = self.c0(r)
        elif d == 1:
            g = self.xor2(self.c0(r + 1), self.or2(self.c0(r), self.b(r)))
        else:
            g = self.xor2(self.C(d - 1, r + 1), self.or2(self.C(d - 1, r), self.C(d - 2, r)))
        self.gate[k] = g
        return g

    def grammar(self):
        ts = sorted(self.bvar)
        step = 2 if self.mode == "odd" else 1
        lastT = self.n * 2 + 1  # known-one slot constrains next slot (already forced 0)
        for t in ts:
            u = t + step
            if u in self.bvar:
                self.clauses.append([-self.bvar[t], -self.bvar[u]])


def build(col0, n, delta, S, mode="dense", assume_lits=False):
    e = GEnc(col0, n, mode)
    M = 2 * n + delta
    lits = []
    for s in range(S):
        for j in (0, 1):
            g = e.C(M + s, s + j)
            if assume_lits:
                a = e.new()
                e.clauses.append([-a, g])
                lits.append(((s, j), a))
            else:
                e.clauses.append([g])
    e.grammar()
    return e, lits


def solve(col0, n, delta, S, mode="dense", want_model=False):
    e, _ = build(col0, n, delta, S, mode)
    sol = Cadical153(bootstrap_with=e.clauses)
    ok = sol.solve()
    model = None
    if ok and want_model:
        m = set(x for x in sol.get_model() if x > 0)
        model = {t: (v in m) for t, v in e.bvar.items()}
    sol.delete()
    return ok, model, e


def model_to_b(model, n, L, mode):
    b = 1 << (2 * n + 1)
    for t, v in model.items():
        if v and t < L:
            b |= 1 << t
    return b


def max_survival(col0, n, delta, Smax, mode="dense"):
    lo, hi = 0, Smax
    if solve(col0, n, delta, Smax, mode)[0]:
        return Smax
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if solve(col0, n, delta, mid, mode)[0]:
            lo = mid
        else:
            hi = mid - 1
    return lo


# ------------------------------------------------------------------ tests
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


def test_parity(trials=300, seed=1):
    """(1) bitwise engine == Lean reconLeft on random carriers (P=2, odd mode);
       (2) bitwise engine == straight forward Rule30 evolution consistency (any P)."""
    rnd = random.Random(seed)
    bad = 0
    for _ in range(trials):
        N = rnd.randint(20, 40)
        a = [rnd.random() < 0.5 for _ in range(N)]
        b = 0
        for i, v in enumerate(a):
            if v:
                b |= 1 << (2 * i + 1)
        L = 2 * N + 2
        D = rnd.randint(2, 14)
        C = columns([1, 0], b, L, D)
        aa = lambda i: a[i] if i < N else False
        memo = {}
        for d in range(D + 1):
            for r in range(0, L - d - 1):
                if r + d > 2 * N - 1:
                    continue
                if bool((C[d] >> r) & 1) != recon_ref(aa, d, r, memo):
                    bad += 1
    print("parity vs Lean reconLeft violations:", bad)
    return bad == 0


def forward_check(P_list=(3, 4, 5, 7, 11, 16), seed=2):
    """Independent check of the column recursion: build a random finite-left space-time
    diagram by forward Rule 30, read col0/col+1, rebuild left columns, compare."""
    rnd = random.Random(seed)
    bad = 0
    for _ in range(60):
        W = 40
        T = 30
        # random initial row on x in [-W, W]
        row = {x: rnd.random() < 0.5 for x in range(-W - T - 2, W + T + 3)}
        for x in row:
            if x < -W:
                row[x] = False
        hist = [dict(row)]
        for t in range(T):
            cur = hist[-1]
            nxt = {}
            for x in range(-W - T, W + T + 1):
                nxt[x] = cur.get(x - 1, False) ^ (cur.get(x, False) or cur.get(x + 1, False))
            hist.append(nxt)
        c0 = [hist[t][0] for t in range(T)]
        b1 = [hist[t][1] for t in range(T)]
        c0i = sum(int(v) << t for t, v in enumerate(c0))
        bi = sum(int(v) << t for t, v in enumerate(b1))
        C1 = (c0i >> 1) ^ (c0i | bi)
        Cs = [c0i, C1]
        for d in range(2, 8):
            Cs.append((Cs[d - 1] >> 1) ^ (Cs[d - 1] | Cs[d - 2]))
        for d in range(1, 8):
            for t in range(T - d - 1):
                if bool((Cs[d] >> t) & 1) != hist[t][-d]:
                    bad += 1
    print("forward Rule30 consistency violations:", bad)
    return bad == 0


def test_sat_vs_bitwise(seed=3):
    """SAT model must pass bitwise survival; P=2 SAT result must equal old survivor_sat max stage."""
    rnd = random.Random(seed)
    bad = 0
    cases = [([1, 0], 2, 5, "odd"), ([1, 0], 3, 5, "odd"), ([1, 1, 0], 3, 5, "dense"),
             ([1, 0, 0, 1], 4, 6, "dense"), ([1, 0, 1, 1, 0], 4, 7, "dense")]
    for col0, n, delta, mode in cases:
        for S in (2, 4, 6):
            ok, model, e = solve(col0, n, delta, S, mode, want_model=True)
            if ok:
                M = 2 * n + delta
                L = M + 2 * S + 6
                b = model_to_b(model, n, L, mode)
                got = survival(col0, n, delta, b, S)
                if got < S:
                    bad += 1
    print("SAT-model vs bitwise survival violations:", bad)
    return bad == 0


def test_p2_matches_old():
    """Reproduce known period-2 table via the general engine in 'odd' mode."""
    import survivor_sat as old
    bad = 0
    for delta, n, S in [(5, 2, 3), (5, 3, 4), (6, 2, 2), (7, 4, 4), (8, 5, 5), (9, 2, 5), (5, 7, 6), (6, 9, 5)]:
        a = old.solve(delta, n, S)[0]
        b = solve([1, 0], n, delta, S, "odd")[0]
        if a != b:
            bad += 1
            print("MISMATCH", delta, n, S, a, b)
    print("P=2 general vs old survivor_sat mismatches:", bad)
    return bad == 0


if __name__ == "__main__":
    ok = test_parity() & forward_check() & test_sat_vs_bitwise() & test_p2_matches_old()
    print("ALL OK" if ok else "FAILURES")
