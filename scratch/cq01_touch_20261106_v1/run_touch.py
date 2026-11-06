#!/usr/bin/env python3
"""run_touch.py -- build the real library, then run the three toy files against it.

    python run_touch.py

Writes read_out.txt, wired_out.txt and attempts_out.txt. `CQ_Wired.lean` should exit 0;
`CQ_Attempts.lean` exits non-zero on purpose (A5 and A6 are meant to fail) and its log is the record
of the goal states at the point of contact.
"""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent.parent / "lean"


def run(args, cwd, out=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    if out:
        (HERE / out).write_text((p.stdout or "") + (p.stderr or ""), encoding="utf-8")
    return p.returncode


def main():
    print(f"library root: {LEAN}")
    rc = run([ "lake", "build", "Ruliology.CellularAutomata.Rule30PeriodTwoSideways" ], LEAN)
    print(f"lake build                 exit={rc}")
    if rc != 0:
        print("build failed; nothing to touch")
        return 1

    results = {}
    for f, out, expect_zero in (
        ("CQ_Read.lean", "read_out.txt", True),
        ("CQ_Wired.lean", "wired_out.txt", True),
        ("CQ_Bridged.lean", "bridged_out.txt", True),
        ("CQ_Tests.lean", "tests_out.txt", True),
        ("CQ_Attempts.lean", "attempts_out.txt", False),
    ):
        rc = run(["lake", "env", "lean", str(HERE / f)], LEAN, out)
        results[f] = rc
        verdict = "as expected" if (rc == 0) == expect_zero else "UNEXPECTED"
        print(f"{f:18s} exit={rc}   {verdict}")

    # T6..T10
    rc = run([sys.executable, "tests.py"], HERE, "python_tests_out.txt")
    print(f"{'tests.py':18s} exit={rc}   {'as expected' if rc == 0 else 'UNEXPECTED'}")
    results["tests.py"] = rc

    # a sorry-free file must be sorry-free by Lean's own transitive audit
    bridged = (HERE / "bridged_out.txt").read_text(encoding="utf-8", errors="replace")
    dirty = [l for l in bridged.splitlines() if "sorryAx" in l]
    print(f"bridged sorryAx mentions: {len(dirty)}" + ("" if not dirty else f"   {dirty[:2]}"))

    ok = (all(results[f] == 0 for f in ("CQ_Read.lean", "CQ_Wired.lean", "CQ_Bridged.lean",
                                        "CQ_Tests.lean", "tests.py"))
          and results["CQ_Attempts.lean"] != 0 and not dirty)
    print()
    print("RESULT:", "OK" if ok else "CHECK THE LOGS")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
