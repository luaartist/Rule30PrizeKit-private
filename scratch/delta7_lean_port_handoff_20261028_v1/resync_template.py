#!/usr/bin/env python3
"""Resync: Bool.and peel rename + lift block copied verbatim main -> template."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
main = (HERE / "Delta7PortScratch.lean").read_text(encoding="utf-8")
tpath = HERE / "delta7_section_template.lean.txt"
t = tpath.read_text(encoding="utf-8")

t = t.replace("Bool.and_eq_true.mp", "bool_and2_eq_true")

START = "/-- **Lifted branch leaf checker"
END = "-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━\n-- §10.3."


def segment(text):
    a = text.index(START)
    b = text.index(END)
    return text[a:b]


seg_main = segment(main)
a = t.index(START)
b = t.index(END)
t = t[:a] + seg_main + t[b:]
tpath.write_text(t, encoding="utf-8")
print("resynced; bool_and2 count:", t.count("bool_and2_eq_true"),
      "| hLift hSurv:", t.count("exact hLift hSurv"))
