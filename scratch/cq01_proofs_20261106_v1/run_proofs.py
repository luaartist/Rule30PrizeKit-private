#!/usr/bin/env python3
"""run_proofs.py -- check the Lean file and then verify every theorem's content in Python.

    python run_proofs.py

Writes `check_out.txt` (Lean) and `verify_out.txt` (statements). Exits non-zero if either fails.
`sorry` warnings are expected — exactly two declarations use them and both are documented in
PROOFS.md.
"""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    ok = True

    lean = subprocess.run(["lean", "UEmpty.lean"], cwd=HERE, capture_output=True, text=True)
    (HERE / "check_out.txt").write_text(lean.stdout + lean.stderr, encoding="utf-8")
    errors = [l for l in (lean.stdout + lean.stderr).splitlines() if ": error" in l]
    sorries = [l for l in (lean.stdout + lean.stderr).splitlines() if "declaration uses `sorry`" in l]
    print(f"lean UEmpty.lean           exit={lean.returncode}  errors={len(errors)}  "
          f"sorries={len(sorries)}")
    for l in errors:
        print("   ", l[:150])
    ok &= lean.returncode == 0 and not errors

    py = subprocess.run([sys.executable, "verify_statements.py"], cwd=HERE,
                        capture_output=True, text=True)
    (HERE / "verify_out.txt").write_text(py.stdout + py.stderr, encoding="utf-8")
    print(f"verify_statements.py       exit={py.returncode}")
    ok &= py.returncode == 0

    print()
    log = (HERE / "check_out.txt").read_text(encoding="utf-8", errors="replace")
    clean = len(re.findall(r"depends on axioms: \[(?!.*sorryAx)[^\]]*\]", log)) + \
            len(re.findall(r"does not depend on any axioms", log))
    dirty = len(re.findall(r"depends on axioms: \[[^\]]*sorryAx[^\]]*\]", log))
    bearers = len(re.findall(r"declaration uses `sorry`", log))
    print(f"axiom closures: {clean} clean; {bearers} sorry-bearing; "
          f"{dirty - bearers} completed reductions downstream of the sorryAx")
    print("  see AXIOM_LEDGER.md for the three-way split")
    print("RESULT:", "OK" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
