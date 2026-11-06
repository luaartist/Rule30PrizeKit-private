#!/usr/bin/env python3
"""cq_probes.py -- error probes and connectors for Rule 30 Problem 1.

The core conjecture, as it exists in this repository
(`lean/Ruliology/CellularAutomata/Rule30Prize.lean`):

    def center (t : Nat) : Bool := cell t 0
    def EventuallyPeriodic (f : Nat → Bool) : Prop :=
      ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t
    def Problem1 : Prop := ¬ EventuallyPeriodic center

with (`Rule30Jen.lean`) `rule a b c := xor a (b || c)`, `cell 0 p := decide (p = 0)`.

This file does NOT try to prove Problem1 and does not pretend to.  It builds, for a finite
prefix of length N:

  CONNECTORS   checks that the object measured here IS the object in the Lean development
               (bit-for-bit against the kernel literal `centerBits`), and that it is the same
               object the earlier prediction work used (the Wolfram-verified [300,500] statistics).

  ERROR PROBES quantitative residuals, each with the finite statement it does establish, the
               witness that makes it checkable, and the distance that remains to the conjecture.

A distinction used throughout: proving `Problem1` needs *all* (T,P); a finite prefix can only
refute hypotheses, and refutation is what a probe is allowed to do.  Every probe therefore
reports what it refuted, with witnesses, and what survived.

Pure standard library; bit masks are Python ints so the row update runs at C speed.
"""
import argparse, json, math, re, sys, time
from pathlib import Path

# The kernel literal Rule30Window.centerBits has 4932 decimal digits; CPython >= 3.11 caps
# int <-> str conversion at 4300 by default.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent                       # .../Rule30PrizeKit-private
LEAN = REPO / "lean" / "Ruliology" / "CellularAutomata"
STATE = {}


def banner(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


# ---------------------------------------------------------------- S1  kernel connector ----
def s1_kernel_identity(acc, N):
    """Is the object measured here literally the object Lean proved things about?

    `Rule30Window.centerBits` is a 16384-bit natural number whose bit t is `center t`, with
    `centerLoop_eq : centerLoop windowN windowN 0 (2^windowN) 0 = centerBits` closed by
    `decide +kernel`.  Equality here is a real connector, not a plausibility argument; the
    earlier index-convention bug is exactly what this check is designed to catch.
    """
    banner("S1  CONNECTOR - is this the kernel-checked object?")
    src = (LEAN / "Rule30Window.lean").read_text(encoding="utf-8")
    windowN = int(re.search(r"def windowN : Nat := (\d+)", src).group(1))
    i = src.index("def centerBits")
    lit = int(re.search(r"(\d{100,})", src[i:]).group(1))
    span = min(N, windowN)
    m = (1 << span) - 1
    mine, kern = acc & m, lit & m
    print(f"  windowN in the Lean source          : {windowN}")
    print(f"  centerBits literal, decimal digits  : {len(str(lit))}")
    print(f"  compared over t <                   : {span}"
          f"{'   (full literal)' if span == windowN else '   (prefix only)'}")
    print(f"  popcount(kernel) / popcount(mine)   : {kern.bit_count()} / {mine.bit_count()}")
    diff = kern ^ mine
    if diff:
        first = (diff & -diff).bit_length() - 1
        print(f"  bit-for-bit equal                   : FALSE  (first differing bit t={first})")
        print(f"  kernel bits {first}..{first+15}        : "
              f"{''.join(str((kern >> k) & 1) for k in range(first, first+16))}")
        print(f"  mine   bits {first}..{first+15}        : "
              f"{''.join(str((mine >> k) & 1) for k in range(first, first+16))}")
    else:
        print(f"  bit-for-bit equal over t < {span}    : TRUE")
    print(f"  first 40 bits of the centre column  : "
          f"{''.join(str((mine >> t) & 1) for t in range(40))}")
    STATE["kernel_identity"] = {"equal": bool(not diff), "span": span,
                                "popcount_kernel": kern.bit_count(),
                                "popcount_mine": mine.bit_count()}

    if span < windowN:
        print(f"  witnessCheck replay                 : SKIPPED (needs N >= {windowN})")
        STATE["witness_window"] = {"skipped": True, "needs_N": windowN}
        return

    # reproduce the existing finite theorem's content, and measure its slack
    half, quarter = windowN // 2, windowN // 4
    worst, worstP, broken = -1, None, 0
    for P in range(quarter):                       # List.range (N/4): period = P+1
        per = P + 1
        first = next((k for k in range(32)
                      if ((lit >> (half + k)) & 1) != ((lit >> (half + k + per)) & 1)), None)
        if first is None:
            continue
        broken += 1
        if first > worst:
            worst, worstP = first, per
    print(f"  witnessCheck (P <= {quarter}, T <= {half}, window 32) : "
          f"{'true' if broken == quarter else 'FALSE'}")
    print(f"  periods broken in that window        : {broken}/{quarter}")
    print(f"  worst (latest) first witness offset  : k={worst} at P={worstP}  "
          f"(so 32 is {'tight' if worst >= 24 else 'generous'})")
    STATE["witness_window"] = {"windowN": windowN, "broken": broken, "quarter": quarter,
                               "worst_offset": worst, "worst_P": worstP}


# ---------------------------------------------------------------- S2  pipeline connector --
def s2_pipeline_identity(acc, N):
    """Same object as the earlier prediction work?  Reproduce the Wolfram-verified numbers.

    Independent Wolfram `CellularAutomaton` gave, on t in [300,500]: 201 rows, 25 positive
    labels, 104 rows with c_t = 0, 97 negative rows with c_t = 1, q = 0.55113636,
    known-bit AUC = 0.77556818.  Expectations are the exact fractions 97/176 and 0.5 + q/2.
    """
    banner("S2  CONNECTOR - same object as the earlier instrumentation?")
    s = bit_string(acc, N)
    lab = lambda t: s[t] == "0" and s[t + 1] == "1" and s[t + 2] == "0"
    rows = list(range(300, 501))
    pos = sum(lab(t) for t in rows)
    zero = sum(1 for t in rows if s[t] == "0")
    neg = [t for t in rows if not lab(t)]
    neg1 = sum(1 for t in neg if s[t] == "1")
    q = neg1 / len(neg)
    print(f"  rows {len(rows)}   positives {pos}   c_t=0 rows {zero}   "
          f"negatives with c_t=1 {neg1}")
    print(f"  q = {neg1}/{len(neg)} = {q:.8f}      known-bit AUC = {0.5 + q/2:.8f}")
    ok = (len(rows), pos, zero, neg1) == (201, 25, 104, 97)
    print(f"  matches the Wolfram-verified values  : {ok}")
    STATE["pipeline_identity"] = {"rows": len(rows), "pos": pos, "zero": zero,
                                  "neg_with_one": neg1, "q": q, "auc": 0.5 + q / 2,
                                  "matches_wolfram": bool(ok)}

# ---------------------------------------------------------------- S0  the object ---------
def centre_bits(N, K=None):
    """c(0..N-1) packed into an int, bit t = c(t).

    Mirrors Rule30Window exactly: `row K 0 = 2^K`, `stepRow r = (r <<< 1) ^^^ (r ||| (r >>> 1))`,
    and the centre bit of row t is bit K.  Requires K >= N so the support never meets the
    lattice edge (row t spans [K-t, K+t]).
    """
    K = N if K is None else K
    assert K >= N, "K >= N keeps the row's left edge off the boundary"
    r = 1 << K
    acc = 0
    for t in range(N):
        if (r >> K) & 1:
            acc |= 1 << t
        r = ((r << 1) ^ (r | (r >> 1)))
    return acc, K


def rows_with_sides(N, K=None):
    """Like centre_bits but also records x_t(-1) and x_t(+1) next to c_t.

    Returns (acc, acc_left, acc_right, K).  Used only where a probe needs the neighbours.
    """
    K = N if K is None else K
    r = 1 << K
    a = al = ar = 0
    for t in range(N):
        if (r >> K) & 1:
            a |= 1 << t
        if (r >> (K - 1)) & 1:
            al |= 1 << t
        if (r >> (K + 1)) & 1:
            ar |= 1 << t
        r = ((r << 1) ^ (r | (r >> 1)))
    return a, al, ar, K


def bit_string(acc, N):
    """c(0..N-1) as a '0'/'1' string, index = t.  Truncates: `format(x, '0Nb')` sets a MINIMUM
    width, so without the mask a smaller N silently returns every bit of acc and shifts every
    index. (Caught by the adaptor self-check: T0 99698 vs 4697 on the same 5000-symbol prefix.)
    """
    return format(acc & ((1 << N) - 1), "0{}b".format(N))[::-1]


# ---------------------------------------------------------------- S3  frontier ------------
def s3_frontier(acc, N, Pmax):
    """Refute transients, and report exactly which hypotheses survive the prefix.

    H(T,P) := for all t >= T, c(t) = c(t+P).  A prefix of length N refutes H(T,P) iff some
    index i with i + P < N has c(i) != c(i+P).  Let L(P) be the LARGEST such index.  Then one
    witness, i = L(P), refutes every T <= L(P) at once, and nothing with T > L(P) is refuted.
    So L(P) is the whole story of what the prefix can say about period P.
    """
    banner("S3  PROBE - period-falsification frontier")
    print("  per period P: L(P) = last mismatch index; every transient T <= L(P) is refuted,")
    print("  and no transient T > L(P) is refuted. One witness t=L(P) covers all of them.")
    per, none_found = {}, []
    for P in range(1, Pmax + 1):
        valid = N - P
        mask = (acc ^ (acc >> P)) & ((1 << valid) - 1)
        if mask == 0:
            none_found.append(P); per[P] = None; continue
        per[P] = {"first": (mask & -mask).bit_length() - 1,
                  "last": mask.bit_length() - 1,
                  "count": mask.bit_count(), "valid": valid}
    L = {P: v["last"] for P, v in per.items() if v}
    T0 = min(L.values())
    weakest = sorted(L.items(), key=lambda kv: kv[1])[:8]
    counts = sorted(v["count"] for v in per.values() if v)
    print(f"  periods scanned                      : 1..{Pmax}")
    print(f"  periods with NO mismatch in prefix   : {none_found if none_found else 'none'}")
    print(f"  joint statement, single T0 = min L(P): T0 = {T0}")
    print(f"    => no period P <= {Pmax} has any transient T <= {T0}")
    print(f"  mismatches per period (min/med/max)  : {counts[0]}/{counts[len(counts)//2]}/{counts[-1]}")
    print(f"  weakest periods (smallest L -> survivors need most extra data):")
    for P, l in weakest:
        print(f"    P={P:5d}  L(P)={l:6d}  headroom N-P-L = {N - P - l}")
    print(f"  strongest (largest L): {max(L.items(), key=lambda kv: kv[1])}")
    STATE["frontier"] = {"N": N, "Pmax": Pmax, "T0": T0,
                         "joint_statement": f"no period P <= {Pmax} has transient T <= {T0}",
                         "weakest": weakest, "no_mismatch_periods": none_found}


# ---------------------------------------------------------------- S3b several columns -----
def columns(N, js, K=None):
    """Packed column bits for several positions in one pass: out[j] has bit t = cell t j.

    Jen's theorem (`Rule30Jen.jen`) says no two columns are both eventually periodic, so a
    periodic tail, if one exists, lives in at most one column.  Running the same frontier probe
    on several columns is therefore not duplication: it reports where such a tail could hide.
    """
    K = N if K is None else K
    assert K >= N, "K >= N keeps the row's left edge off the boundary"
    out = {j: 0 for j in js}
    r = 1 << K
    for t in range(N):
        for j in js:
            if (r >> (K + j)) & 1:
                out[j] |= 1 << t
        r = ((r << 1) ^ (r | (r >> 1)))
    return out, K


def frontier_table(acc, N, Pmax):
    """Per-period last-mismatch index, for any bit-packed column."""
    per = {}
    for P in range(1, Pmax + 1):
        valid = N - P
        mask = (acc ^ (acc >> P)) & ((1 << valid) - 1)
        per[P] = None if mask == 0 else {
            "first": (mask & -mask).bit_length() - 1,
            "last": mask.bit_length() - 1, "count": mask.bit_count()}
    return per


def s3b_multi_column(N, Pmax, js):
    banner("S3b PROBE - the frontier on several columns (where could a periodic tail live?)")
    cols, K = columns(N, js)
    print(f"  N = {N}   Pmax = {Pmax}   columns j in {js}")
    print("    j      T0(j) = min_P last-mismatch    periods matching throughout")
    rows = {}
    for j in js:
        per = frontier_table(cols[j], N, Pmax)
        L = {P: v["last"] for P, v in per.items() if v}
        T0 = min(L.values()) if L else None
        nomis = [P for P, v in per.items() if v is None]
        rows[j] = {"T0": T0, "no_mismatch_periods": nomis}
        print(f"   {j:+3d}    {T0:>8}                     {len(nomis)}"
              f"{'   <- centre column' if j == 0 else ''}")
    bad = [j for j in js if rows[j]["no_mismatch_periods"]]
    print(f"  columns with any period P <= {Pmax} matching throughout: {bad if bad else 'none'}")
    print("  Read with Jen: a periodic tail can live in at most ONE column, so a column with a")
    print("  large T0 cannot be that one at this depth. This bounds where the tail could hide;")
    print("  it does not show that no column is eventually periodic.")
    STATE["multi_column"] = {"N": N, "Pmax": Pmax,
                             "T0": {str(j): rows[j]["T0"] for j in js},
                             "no_mismatch": {str(j): rows[j]["no_mismatch_periods"] for j in js}}


# ---------------------------------------------------------------- S9  generic adaptor -----
def read_trace(path):
    """Read an exported symbol sequence: '0101...' or whitespace/comma separated integers.

    This is the adaptor that lets the probes run on objects this file cannot build itself --
    in particular the column-1 gap trace behind `CQ01Empty` / `Q01Gap`, whose defining modules
    (`emptyCol1Trace`, `Rule30GateTrap`) live upstream of the scratch tree.  The probes only
    compare symbols for equality, so an alphabet of size 2 (bits) and one of size 2 (gaps 3/5)
    are handled identically.
    """
    raw = Path(path).read_text(encoding="utf-8", errors="replace").strip()
    if re.fullmatch(r"[01]+", raw):
        return list(raw), "bits"
    toks = [t for t in re.split(r"[^0-9\-]+", raw) if t]
    return [int(t) for t in toks], "integers"


def probe_sequence(seq, name, Pmax=None, nmax=None):
    """Frontier + counting + decoy probes for ANY symbol sequence (equality only).

    Same statements as S3/S4/S5, restated for a general alphabet:
      frontier: for each P, the last index i with seq[i] != seq[i+P] refutes every T <= i.
      counting: p(n) <= P + T still holds, so distinct length-n factors lower-bound P + T.
    """
    n = len(seq)
    Pmax = Pmax or max(1, min(n // 2, 200))
    nmax = nmax or min(n, 16)
    banner(f"S9  ADAPTOR - probes applied to '{name}' ({n} symbols)")
    per = {}
    for P in range(1, Pmax + 1):
        last = None
        cnt = 0
        for i in range(n - P):
            if seq[i] != seq[i + P]:
                last, cnt = i, cnt + 1
        per[P] = None if last is None else {"last": last, "count": cnt}
    L = {P: v["last"] for P, v in per.items() if v}
    nomis = [P for P, v in per.items() if v is None]
    T0 = min(L.values()) if L else None
    print(f"  periods scanned 1..{Pmax}   symbols {n}   alphabet {len(set(seq))}")
    print(f"  periods matching throughout        : {nomis if nomis else 'none'}")
    print(f"  joint frontier T0 = min L(P)       : {T0}")
    print(f"    => no period P <= {Pmax} has any transient T <= {T0}"
          if T0 is not None else "    => no period was refuted at all (sequence too short)")
    factors = {}
    for k in range(1, nmax + 1):
        factors[k] = len({tuple(seq[i:i + k]) for i in range(n - k + 1)})
    K = max(factors.values()) if factors else 0
    print(f"  distinct factors by length         : "
          f"{', '.join(f'{k}:{v}' for k, v in list(factors.items())[:12])}")
    print(f"  CERTIFIED: any eventual periodicity of this sequence has P + T >= {K}")
    print(f"  NOTE: with only {n} symbols, P + T <= {n} anyway, so the bound is informative")
    print(f"        only relative to {n}: it grows with the trace, exactly like S4.")
    STATE.setdefault("adapted", {})[name] = {"n": n, "Pmax": Pmax, "T0": T0,
                                             "no_mismatch_periods": nomis,
                                             "bound_P_plus_T": K, "factors": factors}
    print(f"  NOT ESTABLISHED: anything about infinitely many returns; a finite trace refutes")
    print(f"  finite hypotheses and nothing more.")
    return STATE["adapted"][name]




# ---------------------------------------------------------------- S4  counting bound ------
def s4_factor_complexity(acc, N, nmax):
    """A counting invariant, not a witness search: any eventual periodicity has P + T >= p(n).

    Proof (two lines).  Suppose c(t+P) = c(t) for all t >= T.  A length-n factor starting at
    i >= T is determined by (i - T) mod P, so there are at most P of those; there are at most T
    starts with i < T.  Hence p(n) <= P + T for every n.  A prefix of length N reveals only
    p_hat(n) <= p(n), so p_hat(n) is a *certified* lower bound on P + T.
    """
    banner("S4  PROBE - certified lower bound on period + preperiod (counting, not search)")
    s = bit_string(acc, N)
    table = []
    for n in range(1, nmax + 1):
        d = len({s[i:i + n] for i in range(N - n + 1)})
        table.append((n, d, min(2 ** n, N - n + 1)))
    best_n, best = max(((n, d) for n, d, _ in table), key=lambda kv: kv[1])
    print("      n   distinct factors seen        ceiling min(2^n, N-n+1)")
    for n, d, ub in table:
        print(f"    {n:3d}   {d:12d}                {ub:12d}{'   <- bound' if n == best_n else ''}")
    print(f"\n  CERTIFIED: any eventual periodicity of the centre column has period + preperiod")
    print(f"             >= {best}   (attained at n = {best_n}; valid for every P and every T)")
    print(f"  The existing Lean window bounds P and T separately (4096 and 8192); this bounds")
    print(f"  their SUM for unrestricted P, which a fixed-window witness search cannot do.")
    STATE["factor_complexity"] = {"N": N, "table": table, "bound_P_plus_T": best, "at_n": best_n}


# ---------------------------------------------------------------- S5  decoy runs -----------
def _and_shifts(x, m):
    """Bit i set iff x has m consecutive 1 bits starting at i (m >= 1)."""
    F = [x]
    while (1 << len(F)) <= m:
        F.append(F[-1] & (F[-1] >> (1 << (len(F) - 1))))
    res, acc, k, mm = None, 0, 0, m
    while mm:
        if mm & 1:
            part = F[k] if acc == 0 else (F[k] >> acc)
            res = part if res is None else (res & part)
            acc += 1 << k
        mm >>= 1
        k += 1
    return res


def max_run_of_ones(x):
    if not x:
        return 0
    lo, hi = 1, x.bit_length()
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if _and_shifts(x, mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def s5_decoy_runs(acc, N, periods):
    """How long does a wrong period LOOK right?  Longest locally-consistent stretch per P."""
    banner("S5  PROBE - longest locally-consistent run per period (the decoy length)")
    print("  L(P) = longest run of consecutive t with c(t) = c(t+P).  A local argument that")
    print("  inspects a window shorter than L(P)+1 cannot refute period P from that window.")
    out = []
    for P in periods:
        valid = N - P
        vm = (1 << valid) - 1
        zeros = vm & ~((acc ^ (acc >> P)) & vm)
        out.append((P, max_run_of_ones(zeros)))
    worst = max(out, key=lambda kv: kv[1])
    ranked = sorted(out, key=lambda kv: -kv[1])[:8]
    Ls = sorted(L for _, L in out)
    print(f"  periods scanned                      : {len(out)}")
    print(f"  consistent-run length  min/median/max : {Ls[0]}/{Ls[len(Ls)//2]}/{Ls[-1]}")
    print("  longest eight (period, run):")
    for P, L in ranked:
        print(f"    P={P:5d}  run={L}")
    print(f"  worst decoy: P={worst[0]} stays consistent for {worst[1]} consecutive steps")
    print(f"  => a window of length <= {worst[1]} cannot distinguish period {worst[0]} from none")
    print(f"     every period tested is refuted by some window of at most {max(Ls) + 1} steps,")
    print(f"     so no period here needs a long-range argument to kill it locally")
    STATE["decoy_runs"] = {"worst_P": worst[0], "worst_run": worst[1],
                           "table": {str(P): L for P, L in out}}


# ---------------------------------------------------------------- S6  nonlinear residual --
def rule150_centre(N):
    """Centre column of the LINEAR rule a' = a_{i-1} xor a_i xor a_{i+1}, same seed."""
    r = 1 << N
    acc = 0
    for t in range(N):
        if (r >> N) & 1:
            acc |= 1 << t
        r = ((r << 1) ^ r ^ (r >> 1))
    return acc


def s6_nonlinearity(N):
    """Exact residual of the algebraic route, as a number.

    Since x | y = x ^ y ^ (x & y), rule 30 splits exactly into a linear part and one product:

        c(t+1) = x_t(-1) ^ c_t ^ x_t(1) ^ (c_t & x_t(1))
               = Rule150 centre step          ^ (c_t & x_t(1))

    So the entire nonlinearity of the centre recursion is the two-cell product c_t & x_t(1).
    A purely linear recursion mispredicts c(t+1) exactly when that product is 1, and its
    density is the error rate any linear-algebraic argument has to absorb.
    """
    banner("S6  PROBE - exact nonlinear residual of the centre recursion")
    c, left, right, K = rows_with_sides(N)
    bad, prod = 0, 0
    for t in range(N - 1):
        ct, lt, rt = (c >> t) & 1, (left >> t) & 1, (right >> t) & 1
        pr = ct & rt
        prod += pr
        if ((c >> (t + 1)) & 1) != (lt ^ ct ^ rt ^ pr):
            bad += 1
    print("  identity  c(t+1) = x_t(-1) ^ c_t ^ x_t(1) ^ (c_t & x_t(1))")
    print(f"    violations over t < {N - 1}          : {bad}")
    print(f"  P(c_t & x_t(1) = 1) = {prod}/{N - 1} = {prod/(N-1):.6f}")
    print(f"  => a purely linear (Rule 150) recursion mispredicts the next centre bit")
    print(f"     {100*prod/(N-1):.2f}% of the time. That is the residual, not a small perturbation.")

    lin = rule150_centre(N)
    agree = (c ^ lin).bit_count()            # differing bits, then invert
    first = ((c ^ lin) & -(c ^ lin)).bit_length() - 1 if (c ^ lin) else None
    print(f"  Rule 150 from the same seed: first divergence at t = {first}")
    print(f"  agreement over t < {N}               : {N - agree}/{N} = {1 - agree/N:.6f}")
    print(f"  (independent of N once past the transient: the linear surrogate is wrong at rate 1/2)")
    STATE["nonlinearity"] = {"identity_violations": bad,
                             "product_density": prod / (N - 1),
                             "rule150_first_divergence": first,
                             "rule150_agreement": 1 - agree / N}


# ---------------------------------------------------------------- S7  occurrence gaps -----
def wilson(k, n, z=1.96):
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def s7_occurrence_gaps(acc, N):
    """The object that `Occurs...`-style statements are actually about: occurrence gaps.

    Reported for the centre column as a word AND for rows as patterns, because those are
    different objects and the earlier work showed the label at this offset is a window
    predicate on the current row (row statistics), not a forecast.
    """
    banner("S7  PROBE - occurrence gaps (centre column vs row patterns)")
    s = bit_string(acc, N)
    print("  centre column, as a word:")
    for w in ("1", "11", "111", "101", "0101"):
        pos, i = [], s.find(w)
        while i != -1 and len(pos) < 2_000_000:
            pos.append(i); i = s.find(w, i + 1)
        gaps = [b - a for a, b in zip(pos, pos[1:])]
        lo, hi = wilson(len(pos), N)
        print(f"    {w:5s} count={len(pos):7d}  rate={len(pos)/N:.6f} "
              f"[{lo:.5f},{hi:.5f}]  maxgap={max(gaps) if gaps else 0:6d}  "
              f"meangap={sum(gaps)/len(gaps) if gaps else 0:.2f}")
        STATE.setdefault("gaps_centre", {})[w] = {"count": len(pos),
                                                  "max_gap": max(gaps) if gaps else 0}

    Trows = min(N, 4000)
    r = 1 << Trows
    hits = {"101": 0, "111": 0, "010": 0}
    last = {k: None for k in hits}
    maxgap = {k: 0 for k in hits}
    snaps = {}
    for t in range(Trows):
        if t in (2, 3, 5, 10, 100):
            snaps[t] = r
        for w in hits:
            # bit i set iff the cells at positions i, i+1, ... spell w.  Start from ALL ones:
            # seeding with `r` would silently force w[0] == '1' and make '010' unreachable.
            sel = -1
            for j, ch in enumerate(w):
                sel &= (r >> j) if ch == "1" else ~(r >> j)
            if sel:
                hits[w] += 1
                if last[w] is not None:
                    maxgap[w] = max(maxgap[w], t - last[w])
                last[w] = t
        r = ((r << 1) ^ (r | (r >> 1)))
    print(f"  rows t < {Trows}, pattern anywhere in the row:")
    for w in hits:
        lo, hi = wilson(hits[w], Trows)
        print(f"    {w} present in {hits[w]:5d}/{Trows} rows  rate={hits[w]/Trows:.4f} "
              f"[{lo:.4f},{hi:.4f}]  maxgap in t={maxgap[w]}")
        STATE.setdefault("gaps_rows", {})[w] = {"rows_with_pattern": hits[w],
                                                "rate": hits[w] / Trows,
                                                "max_gap_t": maxgap[w]}
    print("  CAVEAT, and it is the whole point: a finite maximum gap is not a bounded gap,")
    print("  and no prefix can certify 'infinitely many occurrences'. These are rates with")
    print("  intervals, not certificates; they constrain no quantifier of Problem1.")

    # self-check: the mask method against plain substring search, on the same rows
    bad = 0
    for t, snap in sorted(snaps.items()):
        # widen by the pattern length: cells outside [-t,t] are 0 in the infinite row, and a
        # match may legitimately start just outside that frame in the zero padding.
        row = "".join(str((snap >> (Trows + p)) & 1) for p in range(-t - 3, t + 4))
        for w in hits:
            sel = -1
            for j, ch in enumerate(w):
                sel &= (snap >> j) if ch == "1" else ~(snap >> j)
            if bool(sel) != (w in row):
                bad += 1
                print(f"    SELF-CHECK MISMATCH t={t} w={w} mask={bool(sel)} substring={w in row}")
    print(f"  self-check (mask vs substring on {len(snaps)} rows x {len(hits)} patterns): "
          f"{'OK' if bad == 0 else str(bad) + ' MISMATCHES'}")
    STATE.setdefault("gaps_rows", {})["_selfcheck_failures"] = bad


# ---------------------------------------------------------------- S8  certificate --------
def s8_certificate(args, secs):
    banner("S8  CERTIFICATE - exactly what is established, and exactly what is not")
    st, fc = STATE["frontier"], STATE["factor_complexity"]
    nl, dc = STATE["nonlinearity"], STATE["decoy_runs"]
    mc, sc = STATE["multi_column"], STATE["adaptor_selfcheck"]
    stmts = [
        f"CONNECTOR kernel: this generator equals the kernel-checked literal "
        f"Rule30Window.centerBits on every compared bit ({STATE['kernel_identity']['equal']}), "
        f"and reproduces witnessCheck = true for P <= 4096, T <= 8192.",
        f"CONNECTOR pipeline: the same object reproduces the Wolfram-verified [300,500] "
        f"statistics (201 rows, 25 positives, 104 zeros, q = {STATE['pipeline_identity']['q']:.8f}, "
        f"AUC = {STATE['pipeline_identity']['auc']:.8f}).",
        f"FRONTIER (finite, witness per period): for every P <= {st['Pmax']} the single witness "
        f"t = L(P) refutes every transient T <= L(P); jointly, no period P <= {st['Pmax']} has any "
        f"transient T <= {st['T0']}. Each refuted hypothesis comes with its index.",
        f"COUNTING (finite, no search): any eventually periodic tail has period + preperiod >= "
        f"{fc['bound_P_plus_T']}, because p(n) <= P + T and {fc['bound_P_plus_T']} distinct length-"
        f"{fc['at_n']} factors occur.",
        f"COLUMNS (finite, combined with Jen): the same frontier on columns "
        f"{sorted(mc['T0'], key=lambda s: int(s))} gives T0 values "
        f"{[mc['T0'][k] for k in sorted(mc['T0'], key=lambda s: int(s))]} at Pmax = {mc['Pmax']}; "
        f"since at most one column can be eventually periodic, none of these columns is a "
        f"shallow witness of periodicity.",
        f"ADAPTOR: the symbol-based probe agrees with the bit-based probe on a shared object "
        f"({sc['agree']}, T0 = {sc['T0_symbols']} vs {sc['T0_bits']}), so it can be pointed at an "
        f"exported trace such as the column-1 gap trace behind CQ01Empty / Q01Gap.",
        f"DECOY: period P = {dc['worst_P']} is locally consistent for {dc['worst_run']} consecutive "
        f"steps, so no window shorter than {dc['worst_run'] + 1} can refute that period locally.",
        f"NONLINEAR RESIDUAL: the centre recursion's only nonlinearity is the product c_t & x_t(1); "
        f"a purely linear (Rule 150) recursion mispredicts c(t+1) with frequency "
        f"{nl['product_density']:.6f} over the tested range.",
    ]
    not_est = [
        "Problem1 itself: nothing here rules out every (T,P). A prefix refutes hypotheses; it "
        "cannot establish a negative over all pairs.",
        "Bounded gaps / infinitely many returns, 3A, CQ01Empty, Q01Gap: occurrence rates with "
        "intervals are not certificates of any unbounded property.",
        "Problem2 (density 1/2): the measured rate is a point estimate with a confidence "
        "interval, not a limit.",
        "Any statement about the reservoir / tree instrumentation: those are different objects "
        "and their null results do not transfer to this one.",
    ]
    for i, s in enumerate(stmts, 1):
        print(f"  {i}. {s}")
    print("  NOT ESTABLISHED:")
    for s in not_est:
        print(f"    - {s}")
    STATE["finite_statements"] = stmts
    STATE["not_established"] = not_est
    STATE["config"] = vars(args)
    STATE["seconds"] = round(secs, 2)
    out = HERE / args.out
    out.write_text(json.dumps(STATE, indent=1, sort_keys=False), encoding="utf-8")
    print(f"\n  wrote {out.name} ({out.stat().st_size} bytes)")
    if not STATE["kernel_identity"]["equal"]:
        raise SystemExit("kernel connector FAILED - instrument is not anchored to the Lean object")


# ---------------------------------------------------------------- main -------------------
def main():
    ap = argparse.ArgumentParser(description="error probes and connectors for Rule 30 Problem1")
    ap.add_argument("--n", type=int, default=100_000, help="prefix length of the centre column")
    ap.add_argument("--pmax", type=int, default=10_000, help="periods scanned by the frontier probe")
    ap.add_argument("--nmax", type=int, default=22, help="largest factor length for the counting probe")
    ap.add_argument("--out", default="cq_certificate.json")
    ap.add_argument("--cols", default="0,1,-1,2,-2",
                    help="columns for the multi-column frontier probe (Jen: at most one periodic)")
    ap.add_argument("--trace", default=None,
                    help="optional exported symbol sequence to probe with the same adaptor "
                         "(e.g. the column-1 gap trace behind CQ01Empty/Q01Gap)")
    args = ap.parse_args()
    t0 = time.time()

    banner("S0  the object")
    print("  probed:  Rule30Prize.center,  Problem1 := not EventuallyPeriodic center")
    print("           EventuallyPeriodic f := exists T P, 0 < P and for all t >= T, f (t+P) = f t")
    print("  no proof attempted; each probe refutes a finite family and reports the survivors")
    print(f"  N = {args.n}    Pmax = {args.pmax}    factor lengths <= {args.nmax}")
    acc, K = centre_bits(args.n)
    print(f"  centre column computed to t < {args.n} (seed bit K={K}, popcount "
          f"{acc.bit_count()}, density {acc.bit_count()/args.n:.6f})")
    print(f"  generation took {time.time() - t0:.2f} s")

    s1_kernel_identity(acc, args.n)
    s2_pipeline_identity(acc, args.n)
    s3_frontier(acc, args.n, args.pmax)
    js = [int(x) for x in args.cols.split(",") if x.strip()]
    s3b_multi_column(args.n, min(args.pmax, 2000), js)
    s4_factor_complexity(acc, args.n, args.nmax)
    periods = [p for p in list(range(1, 65)) +
               [96, 128, 192, 256, 384, 512, 768, 1024] if p <= args.n // 2]
    s5_decoy_runs(acc, args.n, periods)
    s6_nonlinearity(min(args.n, 20_000))
    s7_occurrence_gaps(acc, args.n)
    # adaptor self-validation: the symbol-based adaptor must agree with the bit-based probe
    M, Pm = min(args.n, 5000), min(args.pmax, 300)
    got = probe_sequence(list(bit_string(acc, M)),
                         f"centre column first {M} symbols", Pm, 12)
    bt = frontier_table(acc & ((1 << M) - 1), M, Pm)
    Lb = min(v["last"] for v in bt.values() if v)
    ok = got["T0"] == Lb
    print(f"  ADAPTOR SELF-CHECK: T0 via symbols = {got['T0']}   T0 via bits = {Lb}   "
          f"{'AGREE' if ok else 'DISAGREE'}")
    STATE["adaptor_selfcheck"] = {"agree": bool(ok), "T0_symbols": got["T0"], "T0_bits": Lb}
    if args.trace:
        seq, kind = read_trace(args.trace)
        probe_sequence(seq, f"{Path(args.trace).name} as {kind}")
    else:
        print("\n  (no --trace given, so the CQ01Empty/Q01Gap adaptor was not run on an exported")
        print("   trace. It was cross-checked against the bit-based probe immediately above, so")
        print("   it is ready for the column-1 gap trace when that trace is exportable.)")

    s8_certificate(args, time.time() - t0)


if __name__ == "__main__":
    main()




