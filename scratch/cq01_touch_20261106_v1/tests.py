#!/usr/bin/env python3
"""tests.py -- T6..T10 for the toy models.

T6  cross-language: the prefix Lean printed equals the Python exporter's, symbol for symbol
T7  FALSIFICATION ATTEMPT: does the post-146 {3,5} gap law survive a 3x longer horizon?
T8  onset minimality: is 146 really the first onset after which every gap is 3 or 5?
T9  frontier sharpness: is `lastMismatch P 500` the true last break, and does L+1 survive?
T10 ledger consistency: the three-way axiom split agrees across both scripts and logs
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROOFS = HERE.parent / "cq01_proofs_20261106_v1"
sys.path.insert(0, str(HERE.parent / "u_empty_export_20261106_v1"))
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass
import u_empty_export as X

FAIL = []


def check(tag, name, ok, detail=""):
    print(f"  {'PASS' if ok else 'FAIL'}  {tag}  {name}" + (f"   {detail}" if detail else ""))
    if not ok:
        FAIL.append(f"{tag} {name}")


def gaps_of(u, S):
    b = [s for s in range(S) if u[s]]
    return b, [(x, y, y - x) for x, y in zip(b, b[1:])]


def main():
    u = X.u_bitset(1400)
    ub = lambda s: u[s]

    # ---- T6 -----------------------------------------------------------------
    print("T6  cross-language prefix check")
    log = (HERE / "tests_out.txt").read_text(encoding="utf-8", errors="replace")
    m = re.search(r"\[(true|false)(?:,\s*(?:true|false))*\]", log)
    if not m:
        check("T6", "Lean #eval output found in tests_out.txt", False)
    else:
        lean_prefix = [w.strip() == "true" for w in m.group(0).strip("[]").split(",")]
        py_prefix = [ub(s) for s in range(len(lean_prefix))]
        check("T6", f"Lean prefix ({len(lean_prefix)} symbols) == Python exporter",
              lean_prefix == py_prefix,
              "" if lean_prefix == py_prefix else
              f"first diff at {next(i for i in range(len(py_prefix)) if lean_prefix[i] != py_prefix[i])}")

    # ---- T7 -----------------------------------------------------------------
    print()
    print("T7  falsification attempt: {3,5} gap law at a 3x horizon")
    blacks, g = gaps_of(u, 1200)
    post = [t for t in g if t[0] >= 146]
    bad = [t for t in post if t[2] not in (3, 5)]
    check("T7", f"all {len(post)} post-146 gaps below 1200 are 3 or 5", not bad,
          f"violations: {bad[:5]}" if bad else f"alphabet {sorted({t[2] for t in post})}")

    # ---- T8 -----------------------------------------------------------------
    print()
    print("T8  onset: WHAT the two conventions actually give")
    onset = None
    for o in range(0, 147):
        if all(t[2] in (3, 5) for t in g if t[0] >= o):
            onset = o
            break
    # first-position convention: the minimal o with "every gap starting at >= o is 3 or 5"
    check("T8", "minimal onset by FIRST POSITION is 145, not 146", onset == 145, f"got {onset}")
    late = [t for t in g if t[2] not in (3, 5)]
    last_off = late[-1] if late else None
    check("T8b", "last gap outside {3,5} is (144, 146, size 2)",
          last_off == (144, 146, 2), f"got {last_off}")
    # the cut 146 used in `gaps_are_3_or_5` is a START-position cut and is sound
    check("T8c", "every gap STARTING at or after 146 is 3 or 5 (the cut the Lean theorem uses)",
          all(t[2] in (3, 5) for t in g if t[0] >= 146))
    check("T8d", "minimal start-position cut is 145 (146 is sound but not minimal)", onset == 145,
          "'146' = starts at >=146; the true minimum is 145")
    check("T8e", "an ENDPOINT cut must be 147, because the offending gap ends at 146",
          all(t[2] in (3, 5) for t in g if t[1] >= 147))

    # ---- T9 -----------------------------------------------------------------
    print()
    print("T9  frontier sharpness for lastMismatch P 500")

    def last_mismatch(P, S=500):
        acc = 0
        for s in range(S - P):
            if ub(s) != ub(s + P):
                acc = s
        return acc

    worst = []
    for P in range(1, 65):
        L = last_mismatch(P)
        genuine = ub(L) != ub(L + P)
        true_last = max((s for s in range(500 - P) if ub(s) != ub(s + P)), default=None)
        survives = all(ub(s) == ub(s + P) for s in range(L + 1, 500 - P))
        if not (genuine and L == true_last and survives):
            worst.append((P, L, genuine, true_last, survives))
    check("T9", "for every P <= 64, lastMismatch is genuine, maximal, and L+1 survives",
          not worst, f"failures: {worst[:3]}" if worst else "64/64")

    # ---- T10 ----------------------------------------------------------------
    print()
    print("T10 axiom ledger consistency")
    ledger = (PROOFS / "AXIOM_LEDGER.md").read_text(encoding="utf-8", errors="replace")
    n_clean = int(re.search(r"CLEAN: (\d+)", ledger).group(1))
    n_adm = int(re.search(r"ADMITTED: (\d+)", ledger).group(1))
    n_sorry = int(re.search(r"SORRY: (\d+)", ledger).group(1))
    check("T10", "ledger splits 54/2/2", (n_clean, n_adm, n_sorry) == (54, 2, 2),
          f"{n_clean}/{n_adm}/{n_sorry}")
    checkout = (PROOFS / "check_out.txt").read_text(encoding="utf-8", errors="replace")
    mentions = len(re.findall(r"depends on axioms: \[[^\]]*sorryAx", checkout))
    bearers = len(re.findall(r"declaration uses `sorry`", checkout))
    check("T10b", "sorryAx mentions == bearers + downstream reductions",
          mentions == bearers + n_adm, f"{mentions} = {bearers} + {n_adm}")
    bridged = (HERE / "bridged_out.txt").read_text(encoding="utf-8", errors="replace")
    check("T10c", "bridged file has zero sorryAx", "sorryAx" not in bridged)
    tests_log = (HERE / "tests_out.txt").read_text(encoding="utf-8", errors="replace")
    check("T10d", "Lean test file has zero sorryAx", "sorryAx" not in tests_log)

    print()
    if FAIL:
        print(f"FAILURES ({len(FAIL)}): {FAIL}")
        return 1
    print("all 10 tests pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
