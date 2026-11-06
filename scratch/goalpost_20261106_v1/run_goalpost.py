#!/usr/bin/env python3
import subprocess, sys
from pathlib import Path
here = Path(__file__).resolve().parent
lean = here.parent.parent / "lean"
r1 = subprocess.run(["lake", "env", "lean", str(here / "GOALPOST.lean")], cwd=lean,
                    capture_output=True, text=True, encoding="utf-8", errors="replace")
(here / "gp_out.txt").write_text((r1.stdout or "") + (r1.stderr or ""), encoding="utf-8")
errs = [l for l in (r1.stdout + r1.stderr).splitlines() if ": error" in l]
sorr = [l for l in (r1.stdout + r1.stderr).splitlines() if "sorry" in l]
print(f"lean GOALPOST.lean  exit={r1.returncode}  errors={len(errs)}  sorries={len(sorr)}")
for l in errs: print("  ", l[:140])
print("RESULT:", "OK" if r1.returncode == 0 else "FAILED")
sys.exit(0 if r1.returncode == 0 else 1)
