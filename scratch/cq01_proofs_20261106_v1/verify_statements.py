#!/usr/bin/env python3
"""verify_statements.py -- check the CONTENT of every theorem in `UEmpty.lean` by independent
computation, so the two `sorry`s are the only unproved things and nothing else is silently wrong.

It also parses the two literals out of the Lean file and compares them with a fresh simulation,
which is the cross-check that matters: the data in the file must be the dynamics, not a transcription.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "u_empty_export_20261106_v1"))
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass
import u_empty_export as X

FAIL = []


def check(name, got, want):
    ok = got == want
    print(f"  {'ok  ' if ok else 'FAIL'}  {name}: {got}" + ("" if ok else f"   (expected {want})"))
    if not ok:
        FAIL.append(name)


def main():
    lean = (HERE / "UEmpty.lean").read_text(encoding="utf-8")
    u = X.u_bitset(1200)          # independent simulation of the same object
    ub = lambda s: u[s]

    print("=" * 78)
    print("A. the exported literals in the Lean file are the dynamics")
    print("=" * 78)
    m = re.search(r"def prefix154 : List Bool :=\s*\[([^\]]+)\]", lean, re.S)
    lit = [w.strip() == "true" for w in m.group(1).split(",") if w.strip()]
    check("prefix154 length", len(lit), 154)
    check("prefix154 == simulation", lit, [ub(s) for s in range(154)])
    m = re.search(r"def blacks401 : List Nat :=\s*\[([^\]]+)\]", lean, re.S)
    bl = [int(w) for w in m.group(1).split(",") if w.strip()]
    check("blacks401 == simulation", bl, [s for s in range(401) if ub(s)])

    print()
    print("=" * 78)
    print("B. every checkpoint theorem")
    print("=" * 78)
    for s, want in ((0, 1), (1, 0), (2, 0), (146, 1), (151, 1), (153, 0), (154, 1), (157, 1)):
        check(f"ub {s}", int(ub(s)), want)
    check("first_gap3 (151,152,153,154)",
          [int(ub(s)) for s in (151, 152, 153, 154)], [1, 0, 0, 1])

    print()
    print("=" * 78)
    print("C. the finite certificates")
    print("=" * 78)
    pairs = list(zip(bl, bl[1:]))
    post = [(a, b, b - a) for a, b in pairs if a >= 146]
    check("post-146 pairs below 401", len(post), 55)
    check("gap 3 count", sum(1 for p in post if p[2] == 3), 11)
    check("gap 5 count", sum(1 for p in post if p[2] == 5), 44)
    check("all gaps in {3,5}", sorted({p[2] for p in post}), [3, 5])

    def factors(S, n):
        w = u[:S]
        return len({tuple(w[i:i + n]) for i in range(S - n + 1)})

    check("distinct factors of length 19 in 200 symbols", factors(200, 19), 43)
    check("factor_growth_witness_20 (43 > 20)", factors(200, 19) > 20, True)

    print()
    print("=" * 78)
    print("D. periodCheck 64 401 and 128 500")
    print("=" * 78)
    for Pmax, Smax in ((64, 401), (128, 500)):
        bad = []
        for P in range(1, Pmax + 1):
            if not any(ub(s) != ub(s + P) for s in range(Smax - P + 1)):
                bad.append(P)
        check(f"every P <= {Pmax} broken within {Smax}", bad, [])

    print()
    print("=" * 78)
    print("E. the structural lemmas (spot check)")
    print("=" * 78)
    rows = X.simulate_shrinking(40, 8)
    beyond = [(t, p) for t in range(len(rows)) for p in range(t + 1, 12) if rows[t][p] != 0]
    check("drv_empty_of_lt: p > t is white", beyond, [])
    base = lambda t: 1 if t % 2 == 0 else 0
    pert = lambda t: base(t) if t != 5 else 1 - base(t)
    W, T = 60, 14
    ra = X.simulate_padded(W, T)              # base driver
    A = [0] * (W + T + 3); A[0] = pert(0)     # perturbed driver at time 5
    rB = []
    for t in range(T + 1):
        rB.append(A[:])
        nx = [0] * len(A); nx[0] = pert(t + 1)
        for p in range(1, len(A) - 1):
            nx[p] = A[p - 1] ^ (A[p] | A[p + 1])
        A = nx
    viol = [(t, p) for t in range(T + 1) for p in range(1, 12)
            if ra[t][p] != rB[t][p] and t - p < 5]
    check("drv_congr_driver: no change with t - p < 5", viol, [])
    changed = [(t, p) for t in range(T + 1) for p in range(1, 12) if ra[t][p] != rB[t][p]]
    check("drv_congr_driver: the perturbation is visible somewhere", len(changed) > 0, True)

    print()
    if FAIL:
        print(f"FAILURES: {FAIL}")
        sys.exit(1)
    print("all statements verified against an independent simulation")


if __name__ == "__main__":
    main()
