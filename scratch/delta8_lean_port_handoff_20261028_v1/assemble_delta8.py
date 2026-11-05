#!/usr/bin/env python3
"""Assemble Delta8PortScratch.lean: shared head (lines 1..2545 of the root
Delta=7 file, i.e. everything through the Delta=5 axioms) + delta8 section
template (+ generated fragment in full mode). Scratch-only.
Usage: python -I assemble_delta8.py [theory|full]"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ROOT7 = REPO / "Rule30Delta7SliceCertificateChecker.lean"
TEMPLATE = HERE / "delta8_section_template.lean.txt"
GENERATED = HERE / "delta8_generated_fragment.lean.txt"
OUT = HERE / "Delta8PortScratch.lean"
HEAD_LINES = 2545

mode = sys.argv[1] if len(sys.argv) > 1 else "theory"
lines = ROOT7.read_text(encoding="utf-8").splitlines(keepends=True)
assert "delta5_branch_a_complete_exclusion" in lines[HEAD_LINES - 1], lines[HEAD_LINES - 1]
head = "".join(lines[:HEAD_LINES])

pre, post = TEMPLATE.read_text(encoding="utf-8").split("--GENERATED--")

if mode == "theory":
    OUT.write_text(head + "\n" + pre + "\nend WolframRule30CertificateSoundness\n", encoding="utf-8")
elif mode == "full":
    frag = GENERATED.read_text(encoding="utf-8")
    frag = frag.replace("CHECKERSOUNDF", "checkLeafSemD8Lift_sound false")
    frag = frag.replace("CHECKERSOUNDT", "checkLeafSemD8Lift_sound true")
    frag = frag.replace("CHECKERF", "checkLeafSemD8Lift false")
    frag = frag.replace("CHECKERT", "checkLeafSemD8Lift true")
    OUT.write_text(head + "\n" + pre + frag + post, encoding="utf-8")
else:
    raise SystemExit(f"unknown mode {mode}")
print(f"wrote {OUT} mode={mode}")
