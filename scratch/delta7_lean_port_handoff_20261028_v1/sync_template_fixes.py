#!/usr/bin/env python3
"""Sync the two local fixes (Bool.and peel + lifted r=0 checker) from
Delta7PortScratch.lean into delta7_section_template.lean.txt so the template
can regenerate the main file. Scratch-only."""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAIN = (HERE / "Delta7PortScratch.lean").read_text(encoding="utf-8")
TPL_PATH = HERE / "delta7_section_template.lean.txt"
t = TPL_PATH.read_text(encoding="utf-8")

# 1) lifted checker block: copy verbatim from main
m = re.search(
    r"(/\-- \*\*Lifted branch leaf checker.*?exact hLift\n)",
    MAIN, re.S)
assert m, "lift block not found in main"
lift_block = m.group(1)
anchor = "-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━\n-- §10.3."
assert anchor in t
if "checkLeafSemD7Lift" not in t:
    t = t.replace(anchor, lift_block + "\n" + anchor)
    print("inserted lift block into template")

# 2) sem_valid / exclusion / axioms swaps
swaps = [
    ("checkMod16Forest (checkLeafSemD7 false)", "checkMod16Forest (checkLeafSemD7Lift false)"),
    ("checkMod16Forest (checkLeafSemD7 true)", "checkMod16Forest (checkLeafSemD7Lift true)"),
    ("(Delta7SliceSurvivesBranch false) (checkLeafSemD7 false)",
     "(Delta7SliceSurvivesBranch false) (checkLeafSemD7Lift false)"),
    ("(Delta7SliceSurvivesBranch true) (checkLeafSemD7 true)",
     "(Delta7SliceSurvivesBranch true) (checkLeafSemD7Lift true)"),
    ("delta7_forestF_sem_valid (checkLeafSemD7_sound false)",
     "delta7_forestF_sem_valid (checkLeafSemD7Lift_sound false)"),
    ("delta7_forestT_sem_valid (checkLeafSemD7_sound true)",
     "delta7_forestT_sem_valid (checkLeafSemD7Lift_sound true)"),
    ("#print axioms checkLeafSemD7_sound\n",
     "#print axioms checkLeafSemD7_sound\n#print axioms checkLeafSemD7Lift_sound\n"),
]
for old, new in swaps:
    if old in t:
        t = t.replace(old, new)
        print(f"swapped: {old[:50]}")
    else:
        print(f"(already/absent): {old[:50]}")

TPL_PATH.write_text(t, encoding="utf-8")
print("template synced")
