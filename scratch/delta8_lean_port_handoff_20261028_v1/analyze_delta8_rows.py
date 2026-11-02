#!/usr/bin/env python3
"""Analyze delta8_bfs_rows.csv: branch counts, terminal dup keys, child structure.
Scratch-only. Asserts nothing about Lean; just reports the tree shape."""
import csv
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CSV = HERE.parent / "delta8_bfs_rows_probe_20261028_v1" / "delta8_bfs_rows.csv"

rows = list(csv.DictReader(CSV.open(newline="")))
print("total rows", len(rows), Counter(r["status"] for r in rows))
print("stage0 moduli", Counter(r["n_modulus"] for r in rows if r["stage"] == "0"))

for bit, tag in (("0", "F u3=0"), ("1", "T u3=1")):
    br = [r for r in rows if r["u_prefix"][2] == bit]
    term = [r for r in br if r["status"] != "survives"]
    keys = Counter((r["stage"], r["n_modulus"], r["n_residue"], r["status"]) for r in term)
    dups = {k: c for k, c in keys.items() if c > 1}
    print(f"branch {tag}: rows={len(br)} survives={len(br)-len(term)} terminal={len(term)} "
          f"unique={len(keys)} dups={dups} maxstage={max(int(r['stage']) for r in br)} "
          f"maxmod={max(int(r['n_modulus']) for r in br)}")

# cross-branch duplicate terminal keys
allk = Counter((r["stage"], r["n_modulus"], r["n_residue"], r["status"])
               for r in rows if r["status"] != "survives")
print("cross-branch dup terminal keys:", {k: c for k, c in allk.items() if c > 1})

# child structure per branch: parent survives row -> children at stage+1, same branch,
# residue congruent mod parent modulus
for bit, tag in (("0", "F"), ("1", "T")):
    br = [r for r in rows if r["u_prefix"][2] == bit]
    shapes = Counter()
    bad = []
    for r in br:
        if r["status"] != "survives":
            continue
        s, m, res = int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"])
        ch = [c for c in br if int(c["stage"]) == s + 1 and int(c["n_residue"]) % m == res]
        if not ch:
            bad.append((r, "no children"))
            continue
        cm = {int(c["n_modulus"]) for c in ch}
        shapes[(len(ch), tuple(sorted(cm)))] += 1
        if len(ch) == 1 and cm != {m}:
            bad.append((r, f"1 child moduli {cm}"))
        if len(ch) == 2 and cm != {2 * m}:
            bad.append((r, f"2 children moduli {cm}"))
        if len(ch) == 4 and cm != {4 * m}:
            bad.append((r, f"4 children moduli {cm}"))
        if len(ch) not in (1, 2, 4):
            bad.append((r, f"{len(ch)} children moduli {cm}"))
    print(f"branch {tag} parent shapes (nchildren, moduli): {dict(shapes)} bad={bad[:5]}")
