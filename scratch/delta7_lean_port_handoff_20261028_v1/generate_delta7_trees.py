#!/usr/bin/env python3
"""Generate Delta=7 branch-specific CertTrees + leaf tables from the Wolfram CSV.

Branch = third bit of u_prefix (stage-0 prefix 100 -> u3=0, 101 -> u3=1).
Within a branch, (stage, modulus, residue) is unique. A `survives` row is an
internal node: 1 child at same modulus -> step1, 2 children at 2x modulus -> split2.
A terminal row is a leaf. Emits Lean defs to delta7_generated_fragment.lean.txt
in this folder. No files outside scratch are touched.
"""
import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CSV = HERE.parent / "delta7_delta8_bfs_probe_20261028_v1" / "delta7_bfs_rows.csv"
OUT = HERE / "delta7_generated_fragment.lean.txt"

REASON = {"eliminated_odd_probe": ".oddProbe", "eliminated_GM_collision": ".gmCollision"}


def main():
    rows = list(csv.DictReader(CSV.open(newline="")))
    out = []
    total_nodes = {}
    for branch_bit, tag in (("0", "F"), ("1", "T")):
        br = [r for r in rows if r["u_prefix"][2] == branch_bit]
        by_key = {}
        for r in br:
            key = (int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]))
            assert key not in by_key, f"dup within branch {branch_bit}: {key}"
            by_key[key] = r

        def build(stage, mod, res, depth=0):
            row = by_key.get((stage, mod, res))
            if row is None:
                raise SystemExit(f"missing row branch={branch_bit} {(stage, mod, res)}")
            status = row["status"]
            if status != "survives":
                return f".leaf {stage} {mod} {res} {REASON[status]}"
            children = [
                r for r in br
                if int(r["stage"]) == stage + 1 and int(r["n_residue"]) % mod == res
            ]
            if len(children) == 1:
                c = children[0]
                cm, cr = int(c["n_modulus"]), int(c["n_residue"])
                assert cm == mod and cr == res, (row, c)
                inner = build(stage + 1, cm, cr, depth + 1)
                return f".step1 {stage} {mod} {res} ({inner})"
            if len(children) == 2:
                children.sort(key=lambda c: int(c["n_residue"]))
                c0, c1 = children
                assert int(c0["n_modulus"]) == 2 * mod and int(c0["n_residue"]) == res, (row, c0)
                assert int(c1["n_modulus"]) == 2 * mod and int(c1["n_residue"]) == res + mod, (row, c1)
                i0 = build(stage + 1, 2 * mod, res, depth + 1)
                i1 = build(stage + 1, 2 * mod, res + mod, depth + 1)
                return f".split2 {stage} {mod} {res} ({i0}) ({i1})"
            raise SystemExit(f"bad child count {len(children)} for {row}")

        leaves = sorted(
            (int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]), REASON[r["status"]])
            for r in br if r["status"] != "survives"
        )
        out.append(f"def delta7LeafOk{tag} (stage M r : Nat) (reason : TerminalReason) : Bool :=")
        out.append("  match stage, M, r, reason with")
        for s, m, r, reason in leaves:
            out.append(f"  | {s}, {m}, {r}, {reason} => true")
        out.append("  | _, _, _, _ => false")
        out.append("")
        node_sum = 0
        for root in range(16):
            tree = build(0, 16, root)
            out.append(f"def delta7Tree{tag}{root} : CertTree :=")
            out.append(f"  {tree}")
            out.append("")
        total_nodes[tag] = len(br)
        print(f"branch {branch_bit} ({tag}): rows={len(br)} leaves={len(leaves)}")

    OUT.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"wrote {OUT} ; totals={total_nodes} grand={sum(total_nodes.values())}")


if __name__ == "__main__":
    sys.exit(main())
