#!/usr/bin/env python3
"""Generate Delta=8 branch-specific CertTrees + leaf tables + mod-32 forest
theorem fragment from the Wolfram CSV.

Branch = third bit of u_prefix (100 -> F/u3=0, 101 -> T/u3=1). Within a branch
(stage, modulus, residue) is unique. survives -> step1 (1 child, same M) /
split2 (2 children, 2M) / split4 (4 children, 4M), with exact child-count and
residue assertions. Terminal row -> leaf. Emits delta8_generated_fragment.lean.txt.
The tokens CHECKERF / CHECKERT in forest theorem statements are replaced by the
assembler with the final semantic checker names. Scratch-only."""
import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CSV = HERE.parent / "delta8_bfs_rows_probe_20261028_v1" / "delta8_bfs_rows.csv"
OUT = HERE / "delta8_generated_fragment.lean.txt"

REASON = {"eliminated_odd_probe": ".oddProbe", "eliminated_GM_collision": ".gmCollision"}
ROOTS = 32
ROOT_MOD = 32


def tree_names(tag):
    return [f"delta8Tree{tag}{i}" for i in range(ROOTS)]


def gen_branch(rows, bit, tag):
    br = [r for r in rows if r["u_prefix"][2] == bit]
    by_key = {}
    for r in br:
        key = (int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]))
        assert key not in by_key, f"dup within branch {bit}: {key}"
        by_key[key] = r

    def build(stage, mod, res):
        row = by_key.get((stage, mod, res))
        if row is None:
            raise SystemExit(f"missing row branch={bit} {(stage, mod, res)}")
        if row["status"] != "survives":
            return f".leaf {stage} {mod} {res} {REASON[row['status']]}"
        children = sorted(
            (c for c in br if int(c["stage"]) == stage + 1 and int(c["n_residue"]) % mod == res),
            key=lambda c: int(c["n_residue"]))
        if len(children) == 1:
            c = children[0]
            assert int(c["n_modulus"]) == mod and int(c["n_residue"]) == res, (row, c)
            return f".step1 {stage} {mod} {res} ({build(stage + 1, mod, res)})"
        if len(children) == 2:
            assert [int(c["n_modulus"]) for c in children] == [2 * mod, 2 * mod], (row, children)
            assert [int(c["n_residue"]) for c in children] == [res, res + mod], (row, children)
            return (f".split2 {stage} {mod} {res} ({build(stage + 1, 2 * mod, res)}) "
                    f"({build(stage + 1, 2 * mod, res + mod)})")
        if len(children) == 4:
            assert [int(c["n_modulus"]) for c in children] == [4 * mod] * 4, (row, children)
            assert [int(c["n_residue"]) for c in children] == [res, res + mod, res + 2 * mod, res + 3 * mod], (row, children)
            inner = " ".join(f"({build(stage + 1, 4 * mod, res + j * mod)})" for j in range(4))
            return f".split4 {stage} {mod} {res} {inner}"
        raise SystemExit(f"bad child count {len(children)} for {row}")

    leaves = sorted(
        (int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]), REASON[r["status"]])
        for r in br if r["status"] != "survives")
    out = [f"def delta8LeafOk{tag} (stage M r : Nat) (reason : TerminalReason) : Bool :=",
           "  match stage, M, r, reason with"]
    for s, m, r, reason in leaves:
        out.append(f"  | {s}, {m}, {r}, {reason} => true")
    out.append("  | _, _, _, _ => false")
    out.append("")
    for root in range(ROOTS):
        out.append(f"def delta8Tree{tag}{root} : CertTree :=")
        out.append(f"  {build(0, ROOT_MOD, root)}")
        out.append("")
    print(f"branch {bit} ({tag}): rows={len(br)} leaves={len(leaves)}")
    return out, len(br)


def sum_expr(tag):
    names = tree_names(tag)
    parts = [f"treeNodeCount {n}" for n in names]
    return " +\n    ".join(parts)


def gen_mod32():
    """checkMod32Forest + reusable_slice_certificate_sound_mod32."""
    idx = list(range(32))
    params = " ".join(f"t{i}" for i in idx)
    out = ["/-- Executable validator for a complete initial mod-32 certificate forest. -/",
           "def checkMod32Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)",
           f"    ({' '.join(f't{i}' for i in idx)} : CertTree) : Bool :="]
    lines = [f"  checkCertTree leafOk t{i} 32 {i}" for i in idx]
    out.append(" &&\n".join(lines))
    out.append("")
    out.append("/-- **Mod-32 Reusable Slice Certificate-Checking Theorem**:")
    out.append("    The mod-16 `reusable_slice_certificate_sound_mod16` generalized to 32 roots. -/")
    out.append("theorem reusable_slice_certificate_sound_mod32 (Survives : Nat → Prop)")
    out.append("    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)")
    out.append(f"    ({params} : CertTree)")
    out.append(f"    (hForest : checkMod32Forest leafOk {params} = true)")
    out.append("    (hLeafSound : ∀ s M r reason,")
    out.append("      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :")
    out.append("    ∀ n : Nat, ¬ Survives n := by")
    out.append("  unfold checkMod32Forest at hForest")
    conj = " ∧\n      ".join(f"checkCertTree leafOk t{i} 32 {i} = true" for i in idx)
    out.append(f"  have hSplit :\n      {conj} := by")
    for k in range(31, 0, -1):
        src = "hForest" if k == 31 else f"p{k + 1}.1"
        out.append(f"    have p{k} := bool_and2_eq_true {src}")
    comps = ["p1.1", "p1.2"] + [f"p{k}.2" for k in range(2, 32)]
    out.append(f"    exact ⟨{', '.join(comps)}⟩")
    for i in idx:
        comp = ".".join(["hSplit"] + ["2"] * i + (["1"] if i < 31 else ["2"]))
        # hSplit is right-nested: component i via .2 * i then .1 (last via .2 chain end)
        if i == 0:
            comp = "hSplit.1"
        elif i == 31:
            comp = "hSplit" + ".2" * 31
        else:
            comp = "hSplit" + ".2" * i + ".1"
        out.append(f"  have c{i} := checkCertTree_sound Survives leafOk hLeafSound t{i} 32 {i} {comp}")
    out.append("  intro n")
    disj = " ∨ ".join(f"n % 32 = {i}" for i in idx)
    out.append(f"  rcases (by omega : {disj}) with")
    out.append("    " + " | ".join(f"r{i}" for i in idx))
    for i in idx:
        out.append(f"  · have hEq : n = {i} + (n / 32) * 32 := by omega")
        out.append(f"    rw [hEq]; exact c{i} (n / 32)")
    out.append("")
    return out


def gen_forest_theorems(tag, total):
    names = tree_names(tag)
    arg_lines = []
    for i in range(0, 32, 4):
        arg_lines.append("      " + " ".join(names[i:i + 4]))
    args = "\n".join(arg_lines)
    out = []
    out.append(f"theorem delta8_forest{tag}_node_count_eq_{total} :")
    out.append(f"    {sum_expr(tag)} = {total} := rfl")
    out.append("")
    out.append(f"theorem delta8_forest{tag}_valid :")
    out.append(f"    checkMod32Forest delta8LeafOk{tag}")
    out.append(args + " = true := by")
    out.append("  decide")
    out.append("")
    out.append(f"theorem delta8_forest{tag}_sem_valid :")
    out.append(f"    checkMod32Forest (CHECKER{tag})")
    out.append(args + " = true := by")
    out.append("  decide")
    out.append("")
    out.append(f"theorem delta8_branch_{tag}_complete_exclusion :")
    out.append(f"    ∀ n : Nat, ¬ Delta8SliceSurvivesBranch {'false' if tag == 'F' else 'true'} n :=")
    out.append(f"  reusable_slice_certificate_sound_mod32 (Delta8SliceSurvivesBranch {'false' if tag == 'F' else 'true'}) (CHECKER{tag})")
    for i in range(0, 32, 4):
        out.append("    " + " ".join(names[i:i + 4]))
    out.append(f"    delta8_forest{tag}_sem_valid (CHECKERSOUND{tag})")
    out.append("")
    return out


def main():
    rows = list(csv.DictReader(CSV.open(newline="")))
    out = []
    totals = {}
    for bit, tag in (("0", "F"), ("1", "T")):
        lines, total = gen_branch(rows, bit, tag)
        out += lines
        totals[tag] = total
    out += gen_mod32()
    for tag in ("F", "T"):
        out += gen_forest_theorems(tag, totals[tag])
    grand = totals["F"] + totals["T"]
    out.append("theorem delta8_forests_node_count_total :")
    out.append(f"    ({sum_expr('F')}) +")
    out.append(f"    ({sum_expr('T')}) = {grand} := rfl")
    out.append("")
    OUT.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"wrote {OUT}; totals={totals} grand={grand}")


if __name__ == "__main__":
    sys.exit(main())
