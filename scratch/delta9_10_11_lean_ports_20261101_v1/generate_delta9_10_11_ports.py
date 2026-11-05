#!/usr/bin/env python3
"""
Generate standalone, kernel-verified Lean 4 slice certificate checkers for:
  - Delta = 9  (Rule30Delta9SliceCertificateChecker.lean)
  - Delta = 10 (Rule30Delta10SliceCertificateChecker.lean)
  - Delta = 11 (Rule30Delta11SliceCertificateChecker.lean)
from the Wolfram BFS row outlines in:
  scratch/parallel_modal_verification_20261028_v1/outlines/delta{9,10,11}_bfs_rows.csv
"""
import csv
from pathlib import Path

REPO_ROOT = Path(r"C:\Users\walla\source\repos\Rule30PrizeKit-private")
D7_PATH = REPO_ROOT / "Rule30Delta7SliceCertificateChecker.lean"
OUTLINES = REPO_ROOT / "scratch" / "parallel_modal_verification_20261028_v1" / "outlines"
HERE = REPO_ROOT / "scratch" / "delta9_10_11_lean_ports_20261101_v1"

REASON = {
    "eliminated_odd_probe": ".oddProbe",
    "eliminated_GM_collision": ".gmCollision",
}


def extract_shared_core() -> str:
    lines = D7_PATH.read_text(encoding="utf-8").splitlines()

    def sl(start_1based: int, end_1based: int) -> str:
        return "\n".join(lines[start_1based - 1 : end_1based])

    parts = [
        sl(40, 269),
        "",
        sl(499, 507),
        "",
        sl(548, 691),
        "",
        sl(993, 996),
        "",
        sl(1022, 1294),
        "",
        sl(1337, 1935),
        "",
        sl(2134, 2139),
        "",
        sl(2158, 2262),
        "",
        sl(2321, 2330),
        "",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
        sl(2780, 2804),
    ]
    return "\n".join(parts)


def gen_mod_forest_checker(mod: int) -> str:
    idx = list(range(mod))
    params = " ".join(f"t{i}" for i in idx)
    out = [
        f"/-- Executable validator for a complete initial mod-{mod} certificate forest. -/",
        f"def checkMod{mod}Forest (leafOk : Nat → Nat → Nat → TerminalReason → Bool)",
        f"    ({params} : CertTree) : Bool :=",
    ]
    checks = [f"  checkCertTree leafOk t{i} {mod} {i}" for i in idx]
    out.append(" &&\n".join(checks))
    out.append("")
    out.append(f"/-- **Mod-{mod} Reusable Slice Certificate-Checking Theorem**:")
    out.append(f"    Generalized to {mod} roots (`0 .. {mod - 1} mod {mod}`). -/")
    out.append(f"theorem reusable_slice_certificate_sound_mod{mod} (Survives : Nat → Prop)")
    out.append("    (leafOk : Nat → Nat → Nat → TerminalReason → Bool)")
    out.append(f"    ({params} : CertTree)")
    out.append(f"    (hForest : checkMod{mod}Forest leafOk {params} = true)")
    out.append("    (hLeafSound : ∀ s M r reason,")
    out.append("      leafOk s M r reason = true → ∀ q : Nat, ¬ Survives (r + q * M)) :")
    out.append("    ∀ n : Nat, ¬ Survives n := by")
    out.append(f"  unfold checkMod{mod}Forest at hForest")
    for k in range(mod - 1, 0, -1):
        src = "hForest" if k == mod - 1 else f"p{k + 1}.1"
        out.append(f"  have p{k} := bool_and2_eq_true {src}")
    for i in idx:
        comp = "p1.1" if i == 0 else ("p1.2" if i == 1 else f"p{i}.2")
        out.append(f"  have c{i}_{mod} := checkCertTree_sound Survives leafOk hLeafSound t{i} {mod} {i} {comp}")
    cur_mod = mod
    while cur_mod > 1:
        half = cur_mod // 2
        for r in range(half):
            out.append(
                f"  have c{r}_{half} : ∀ k : Nat, ¬ Survives ({r} + k * {half}) := "
                f"residueLift_dyadic_sound Survives {half} {r} c{r}_{cur_mod} c{r + half}_{cur_mod}"
            )
        cur_mod = half
    out.append("  intro n")
    out.append("  have hEq : n = 0 + n * 1 := by omega")
    out.append("  rw [hEq]; exact c0_1 n")
    out.append("")
    return "\n".join(out)


def gen_topdown11_mod64_forest_block() -> str:
    idx = list(range(64))
    params = " ".join(f"t{i}" for i in idx)
    out = [
        "def checkOctetTopDown11Fast (b3 b4 b5 : Bool) (base : Nat)",
        "    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree) : Bool :=",
        "  let st0 := initD11FullFast b3 b4 b5",
        "  checkCertTreeTopDown11Fast t0 0 64 (base + 0) st0 &&",
        "  checkCertTreeTopDown11Fast t1 0 64 (base + 1) st0 &&",
        "  checkCertTreeTopDown11Fast t2 0 64 (base + 2) st0 &&",
        "  checkCertTreeTopDown11Fast t3 0 64 (base + 3) st0 &&",
        "  checkCertTreeTopDown11Fast t4 0 64 (base + 4) st0 &&",
        "  checkCertTreeTopDown11Fast t5 0 64 (base + 5) st0 &&",
        "  checkCertTreeTopDown11Fast t6 0 64 (base + 6) st0 &&",
        "  checkCertTreeTopDown11Fast t7 0 64 (base + 7) st0",
        "",
        "theorem checkOctetTopDown11Fast_sound (b3 b4 b5 : Bool) (base : Nat)",
        "    (t0 t1 t2 t3 t4 t5 t6 t7 : CertTree)",
        "    (hOct : checkOctetTopDown11Fast b3 b4 b5 base t0 t1 t2 t3 t4 t5 t6 t7 = true) :",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 0) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 1) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 2) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 3) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 4) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 5) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 6) + q * 64)) ∧",
        "    (∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ((base + 7) + q * 64)) := by",
        "  unfold checkOctetTopDown11Fast at hOct",
        "  have p7 := bool_and2_eq_true hOct",
        "  have p6 := bool_and2_eq_true p7.1",
        "  have p5 := bool_and2_eq_true p6.1",
        "  have p4 := bool_and2_eq_true p5.1",
        "  have p3 := bool_and2_eq_true p4.1",
        "  have p2 := bool_and2_eq_true p3.1",
        "  have p1 := bool_and2_eq_true p2.1",
        "  exact ⟨checkRootTreeTopDown11Fast_sound b3 b4 b5 t0 (base + 0) p1.1,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t1 (base + 1) p1.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t2 (base + 2) p2.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t3 (base + 3) p3.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t4 (base + 4) p4.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t5 (base + 5) p5.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t6 (base + 6) p6.2,",
        "         checkRootTreeTopDown11Fast_sound b3 b4 b5 t7 (base + 7) p7.2⟩",
        "",
        "def checkMod64ForestTopDown11Fast (b3 b4 b5 : Bool)",
        f"    ({params} : CertTree) : Bool :=",
    ]
    oct_calls = []
    for j in range(8):
        base = 8 * j
        t_args = " ".join(f"t{base + k}" for k in range(8))
        oct_calls.append(f"  checkOctetTopDown11Fast b3 b4 b5 {base} {t_args}")
    out.append(" &&\n".join(oct_calls))
    out.append("")
    out.append("theorem reusable_slice_certificate_topdown11_sound_mod64 (b3 b4 b5 : Bool)")
    out.append(f"    ({params} : CertTree)")
    out.append(f"    (hForest : checkMod64ForestTopDown11Fast b3 b4 b5 {params} = true) :")
    out.append("    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 n := by")
    out.append("  unfold checkMod64ForestTopDown11Fast at hForest")
    out.append("  have q7 := bool_and2_eq_true hForest")
    out.append("  have q6 := bool_and2_eq_true q7.1")
    out.append("  have q5 := bool_and2_eq_true q6.1")
    out.append("  have q4 := bool_and2_eq_true q5.1")
    out.append("  have q3 := bool_and2_eq_true q4.1")
    out.append("  have q2 := bool_and2_eq_true q3.1")
    out.append("  have q1 := bool_and2_eq_true q2.1")
    for j in range(8):
        base = 8 * j
        t_args = " ".join(f"t{base + k}" for k in range(8))
        q_ref = "q1.1" if j == 0 else ("q1.2" if j == 1 else f"q{j}.2")
        c_vars = ", ".join(f"c{base + k}_64" for k in range(8))
        out.append(
            f"  obtain ⟨{c_vars}⟩ := checkOctetTopDown11Fast_sound b3 b4 b5 {base} {t_args} {q_ref}"
        )
    cur_mod = 64
    while cur_mod > 1:
        half = cur_mod // 2
        for r in range(half):
            out.append(
                f"  have c{r}_{half} : ∀ k : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 ({r} + k * {half}) := "
                f"residueLift_dyadic_sound (Delta11SliceSurvivesBranch b3 b4 b5) {half} {r} c{r}_{cur_mod} c{r + half}_{cur_mod}"
            )
        cur_mod = half
    out.append("  intro n")
    out.append("  have hEq : n = 0 + n * 1 := by omega")
    out.append("  rw [hEq]; exact c0_1 n")
    out.append("")
    return "\n".join(out)


def gen_branch_trees_and_theorems(
    delta: int,
    root_mod: int,
    rows: list,
    k_init: int,
    prefix_str: str,
    tag: str,
    bool_args_str: str,
) -> tuple[str, int]:
    br = [r for r in rows if r["u_prefix"][:k_init] == prefix_str]
    by_key = {}
    for r in br:
        key = (int(r["stage"]), int(r["n_modulus"]), int(r["n_residue"]))
        assert key not in by_key, f"dup key in D={delta} {prefix_str}: {key}"
        by_key[key] = r

    def build(stage: int, mod: int, res: int) -> str:
        row = by_key[(stage, mod, res)]
        if row["status"] != "survives":
            return f".leaf {stage} {mod} {res} {REASON[row['status']]}"
        children = sorted(
            (c for c in br if int(c["stage"]) == stage + 1 and int(c["n_residue"]) % mod == res),
            key=lambda c: int(c["n_residue"]),
        )
        k = len(children)
        if k == 1:
            return f".step1 {stage} {mod} {res} ({build(stage + 1, mod, res)})"
        if k == 2:
            return (
                f".split2 {stage} {mod} {res} "
                f"({build(stage + 1, 2 * mod, res)}) "
                f"({build(stage + 1, 2 * mod, res + mod)})"
            )
        if k == 4:
            inner = " ".join(f"({build(stage + 1, 4 * mod, res + j * mod)})" for j in range(4))
            return f".split4 {stage} {mod} {res} {inner}"
        raise ValueError(f"Unsupported split factor {k}")

    out = []
    names = [f"delta{delta}Tree{tag}{i}" for i in range(root_mod)]
    for root in range(root_mod):
        out.append(f"def delta{delta}Tree{tag}{root} : CertTree :=")
        out.append(f"  {build(0, root_mod, root)}")
        out.append("")

    sum_expr = " +\n    ".join(f"treeNodeCount {n}" for n in names)
    arg_lines = []
    for i in range(0, root_mod, 4):
        arg_lines.append("      " + " ".join(names[i : i + 4]))
    args_block = "\n".join(arg_lines)

    total = len(br)
    out.append(f"theorem delta{delta}_forest{tag}_node_count_eq_{total} :")
    out.append(f"    {sum_expr} = {total} := rfl")
    out.append("")
    if delta == 11:
        for j in range(8):
            base = 8 * j
            oct_names = " ".join(names[base : base + 8])
            out.append(f"theorem delta11_forest{tag}_oct{j}_sem_valid :")
            out.append(f"    checkOctetTopDown11Fast {bool_args_str} {base}")
            out.append(f"      {oct_names} = true := by")
            out.append("  decide")
            out.append("")
        out.append(f"theorem delta11_forest{tag}_sem_valid :")
        out.append(f"    checkMod64ForestTopDown11Fast {bool_args_str}")
        out.append(f"{args_block} = true := by")
        out.append("  unfold checkMod64ForestTopDown11Fast")
        oct_rws = ",\n      ".join(f"delta11_forest{tag}_oct{j}_sem_valid" for j in range(8))
        out.append(f"  rw [{oct_rws}]")
        out.append("  rfl")
        out.append("")
        out.append(f"theorem delta11_branch_{tag}_complete_exclusion :")
        out.append(f"    ∀ n : Nat, ¬ Delta11SliceSurvivesBranch {bool_args_str} n :=")
        out.append(f"  reusable_slice_certificate_topdown11_sound_mod64 {bool_args_str}")
        out.append(args_block)
        out.append(f"    delta11_forest{tag}_sem_valid")
        out.append("")
    else:
        leaf_fn = f"checkLeafSemD{delta}Lift"
        leaf_thm = f"checkLeafSemD{delta}Lift_sound"
        out.append(f"theorem delta{delta}_forest{tag}_sem_valid :")
        out.append(f"    checkMod{root_mod}Forest ({leaf_fn} {bool_args_str})")
        out.append(f"{args_block} = true := by")
        out.append("  decide")
        out.append("")
        out.append(f"theorem delta{delta}_branch_{tag}_complete_exclusion :")
        out.append(f"    ∀ n : Nat, ¬ Delta{delta}SliceSurvivesBranch {bool_args_str} n :=")
        out.append(
            f"  reusable_slice_certificate_sound_mod{root_mod} "
            f"(Delta{delta}SliceSurvivesBranch {bool_args_str}) "
            f"({leaf_fn} {bool_args_str})"
        )
        out.append(args_block)
        out.append(f"    delta{delta}_forest{tag}_sem_valid ({leaf_thm} {bool_args_str})")
        out.append("")
    return "\n".join(out), total


def build_delta9_file(shared_core: str) -> str:
    rows = list(csv.DictReader((OUTLINES / "delta9_bfs_rows.csv").open(encoding="utf-8")))
    branches = [
        ("1000", "FF", "false false"),
        ("1001", "FT", "false true"),
        ("1010", "TF", "true false"),
    ]
    br_blocks = []
    totals = []
    for pref, tag, bargs in branches:
        blk, tot = gen_branch_trees_and_theorems(9, 32, rows, 4, pref, tag, bargs)
        br_blocks.append(blk)
        totals.append((tag, tot))

    br_joined = "\n".join(br_blocks)
    header = """/-!
# Rule 30 `Δ = 9` Slice Certificate Checker (`M = 2 * n + 9`, 485 Rows, 3 Golden-Mean Branches)
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).
-/
"""
    sec9 = f"""
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10. `Δ = 9` Port: Three-Branch Initialization (`1000`, `1001`, `1010`), Stage Machine, Mod-32 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

structure Delta9CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 9) 0 s = true ∧
    subDiag a (2 * n + 9) 1 s = true

def Delta9SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta9CandidateSurvivesFor a n

def Delta9SliceSurvivesBranch (b3 b4 : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta9CandidateSurvivesFor a n ∧
    relCarrier a n 3 = b3 ∧ relCarrier a n 4 = b4

theorem Delta9CandidateSurvivesFor.relCarrier_one {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta9CandidateSurvivesFor.relCarrier_two {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta9CandidateSurvivesFor.relCarrier_gm34 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    (relCarrier a n 3 && relCarrier a n 4) = false := by
  dsimp [relCarrier]
  have hIdx : n + 3 = (n + 2) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 2)

theorem Delta9CandidateSurvivesFor.relCarrier_gm9 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (4 + s) && relCarrier a n (5 + s)) = false := by
  have h1 : 4 + s = (s + 3) + 1 := by omega
  have h2 : 5 + s = (s + 4) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 4) = (n + (s + 3)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 3))

theorem Delta9CandidateSurvivesFor.rawWave_odd_probe9 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (9 + 2 * s) (2 * n + 9 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (9 + 2 * s) (2 * n + 9 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta9CandidateSurvivesFor.rawWave_even_probe9 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (10 + 2 * s) (2 * n + 9 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (10 + 2 * s) (2 * n + 9 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta9CandidateSurvivesFor.even_probe_forces_bit9 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (5 + s) =
      !(rawWave (zeroTop (relCarrier a n) (5 + s)) (10 + 2 * s) (2 * n + 9 + s)) := by
  have hEven := hSurv.rawWave_even_probe9 s
  have hCol : 10 + 2 * s = 2 * (5 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (5 + s) (by omega) (2 * n + 9 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (5 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (5 + s)) (2 * (5 + s)) (2 * n + 9 + s) <;>
  decide

theorem ValidPeriodicCol.eval_at_progression9 {{v : Nat → Bool}} {{delta p : Nat}}
    {{trans : List Bool}} {{per : PTree}}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 9 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 9 + s) = evalPeriodicCol delta p trans per (2 * r + 9 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 9 + s = (2 * r + 9 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 9 + s = (2 * r + 9 + s) + q * (2 * M) := by omega
      _ = (2 * r + 9 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 9 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 9 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 9 + s)]

{gen_mod_forest_checker(32)}

structure ValidStageState9 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (8 + 2 * s) st.1
  hPrev : st.2 = u (4 + s)

def initD9Pair (b3 b4 : Bool) : ColPairState :=
  stepPair 9 false (stepPair 8 b4 (initD7Pair b3))

def initD9Full (b3 b4 : Bool) : StageState :=
  (initD9Pair b3 b4, b4)

theorem initD9Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b3 b4 : Bool) (hb3 : b3 = u 3) (hb4 : b4 = u 4) :
    ValidPeriodicPair u 8 (initD9Pair b3 b4) := by
  unfold initD9Pair
  have h67 : ValidPeriodicPair u 6 (initD7Pair b3) :=
    initD7Pair_valid u hu1 hu2 b3 hb3
  have h78 : ValidPeriodicPair u 7 (stepPair 8 b4 (initD7Pair b3)) :=
    stepPair_preserves_valid u 6 b4 (initD7Pair b3) (fun _ => hb4) h67
  exact stepPair_preserves_valid u 7 false (stepPair 8 b4 (initD7Pair b3)) (by omega) h78

theorem initD9Full_valid {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a n) :
    ValidStageState9 (relCarrier a n) 0 (initD9Full (relCarrier a n 3) (relCarrier a n 4)) :=
  ⟨initD9Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) (relCarrier a n 4) rfl rfl,
   rfl⟩

def advanceStageStatePair9 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 10 + 2 * s
  let dBase := 2 * r + 9 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (11 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair9 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 9 + 2 * s
      let dBase := 2 * r + 9 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 10 + 2 * s
      let dBase := 2 * r + 9 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid9 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (8 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (5 + s)) (9 + 2 * s) (stepPair (10 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (5 + s)) (8 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 5 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (5 + s)) (8 + 2 * s) false pair
    (fun _ => by
      have hDiv : (8 + 2 * s + 2) / 2 = 5 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 8 + 2 * s + 1 = 9 + 2 * s := by omega
  have hEq2 : 8 + 2 * s + 2 = 10 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext9 {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (8 + 2 * s) pair)
    (hBase : 10 + 2 * s ≤ 2 * r + 9 + s)
    (hDiv : (2 * M) % (stepPair (10 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false pair) (2 * r + 9 + s)) =
      relCarrier a (r + q * M) (5 + s) := by
  have hFalsePair := sEvenFalse_valid9 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 9 + 2 * s + 1 = 10 + 2 * s)
  have hEval := hCol1.eval_at_progression9 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit9 s).symm

theorem advanceStageStatePair9_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState9 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair9 s M r st = some st') :
    ValidStageState9 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair9 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 10 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 9 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext9 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid9 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (9 + 2 * s)
          (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (5 + s) - 1 = 9 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (5 + s) (by omega) bNext hbNext
          (stepPair (10 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (9 + 2 * s) false
        (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) (by omega) hFlip
      have hEq1 : 9 + 2 * s + 1 = 8 + 2 * (s + 1) := by omega
      have hEq2 : 9 + 2 * s + 2 = 11 + 2 * s := by omega
      rw [hEq1, hEq2] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 4 + (s + 1) = 5 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair9_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState9 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair9 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair9 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 9 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (9 + 2 * s) st.1 (2 * r + 9 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 8 + 2 * s + 1 = 9 + 2 * s)
      have hEval := hCol1.eval_at_progression9 s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe9 s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair9 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 10 + 2 * s ≤ 2 * r + 9 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 9 + s)) =
          relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext9 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm9 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf9 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair9 k M r st with
      | some st' => runStagesToLeaf9 M r rem (k + 1) st'
      | none => none

def checkLeafSemD9 (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf9 M r s 0 (initD9Full b3 b4) with
  | some st => checkTerminalStageStatePair9 s M r reason st
  | none => false

theorem runStagesToLeaf9_sound {{a : Nat → Bool}} {{M r q : Nat}}
    (hSurv : Delta9CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState9 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf9 M r rem k st = some stFinal →
      ValidStageState9 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf9] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf9] at hRun
      cases hAdv : advanceStageStatePair9 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair9_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf9_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

theorem checkLeafSemD9_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD9 b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta9SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason hLeaf q ⟨a, hSurv, hb3, hb4⟩
  unfold checkLeafSemD9 at hLeaf
  cases hRun : runStagesToLeaf9 M r s 0 (initD9Full b3 b4) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState9 (relCarrier a (r + q * M)) 0 (initD9Full b3 b4) := by
        rw [← hb3, ← hb4]
        exact initD9Full_valid hSurv
      have hFinal0 := runStagesToLeaf9_sound hSurv s 0 (initD9Full b3 b4) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair9_sound hSurv reason stFinal hFinal0 hLeaf

def checkLeafSemD9Lift (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD9 b3 b4 s M r reason ||
  (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason)

theorem checkLeafSemD9Lift_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD9Lift b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta9SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason h q hSurv
  by_cases h1 : checkLeafSemD9 b3 b4 s M r reason = true
  · exact checkLeafSemD9_sound b3 b4 s M r reason h1 q hSurv
  · have hor : checkLeafSemD9 b3 b4 s M r reason = true ∨
        (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) = true := by
      unfold checkLeafSemD9Lift at h
      cases hc : checkLeafSemD9 b3 b4 s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r < 2) && checkLeafSemD9 b3 b4 s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r < 2 := of_decide_eq_true hAnd.1
    cases q with
    | zero =>
        obtain ⟨a, hCand, -, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp only [Nat.zero_mul, Nat.add_zero] at h2le
        omega
    | succ q' =>
        have hLift := checkLeafSemD9_sound b3 b4 s M (r + M) reason hAnd.2 q'
        have hEq : r + (q' + 1) * M = (r + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

set_option maxRecDepth 200000
set_option maxHeartbeats 0

{br_joined}

theorem delta9_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta9SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb3 : relCarrier a n 3 <;> cases hb4 : relCarrier a n 4
  · exact delta9_branch_FF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta9_branch_FT_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta9_branch_TF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction

theorem delta9_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta9CandidateSurvivesFor a n :=
  fun hSurv => delta9_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression9
#print axioms reusable_slice_certificate_sound_mod32
#print axioms initD9Full_valid
#print axioms checkLeafSemD9_sound
#print axioms checkLeafSemD9Lift_sound
#print axioms delta9_forestFF_sem_valid
#print axioms delta9_forestFT_sem_valid
#print axioms delta9_forestTF_sem_valid
#print axioms delta9_slice_complete_exclusion
#print axioms delta9_branch_a_complete_exclusion

end WolframRule30CertificateSoundness
"""
    return header + "\n" + shared_core + "\n" + sec9


def build_delta10_file(shared_core: str) -> str:
    rows = list(csv.DictReader((OUTLINES / "delta10_bfs_rows.csv").open(encoding="utf-8")))
    branches = [
        ("1000", "FF", "false false"),
        ("1001", "FT", "false true"),
        ("1010", "TF", "true false"),
    ]
    br_blocks = []
    for pref, tag, bargs in branches:
        blk, _ = gen_branch_trees_and_theorems(10, 32, rows, 4, pref, tag, bargs)
        br_blocks.append(blk)

    br_joined = "\n".join(br_blocks)
    header = """/-!
# Rule 30 `Δ = 10` Slice Certificate Checker (`M = 2 * n + 10`, 373 Rows, 3 Golden-Mean Branches)
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).
-/
"""
    sec10 = f"""
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10. `Δ = 10` Port (Even `Δ`): Three-Branch Initialization (`1000`, `1001`, `1010`), Two-Step Odd Probe, Mod-32 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

structure Delta10CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 10) 0 s = true ∧
    subDiag a (2 * n + 10) 1 s = true

def Delta10SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta10CandidateSurvivesFor a n

def Delta10SliceSurvivesBranch (b3 b4 : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta10CandidateSurvivesFor a n ∧
    relCarrier a n 3 = b3 ∧ relCarrier a n 4 = b4

theorem Delta10CandidateSurvivesFor.relCarrier_one {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta10CandidateSurvivesFor.relCarrier_two {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta10CandidateSurvivesFor.relCarrier_gm34 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) :
    (relCarrier a n 3 && relCarrier a n 4) = false := by
  dsimp [relCarrier]
  have hIdx : n + 3 = (n + 2) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 2)

theorem Delta10CandidateSurvivesFor.relCarrier_gm10 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (4 + s) && relCarrier a n (5 + s)) = false := by
  have h1 : 4 + s = (s + 3) + 1 := by omega
  have h2 : 5 + s = (s + 4) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 4) = (n + (s + 3)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 3))

theorem Delta10CandidateSurvivesFor.rawWave_even_probe10 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (10 + 2 * s) (2 * n + 10 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (10 + 2 * s) (2 * n + 10 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta10CandidateSurvivesFor.rawWave_odd_probe10 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (11 + 2 * s) (2 * n + 10 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (11 + 2 * s) (2 * n + 10 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta10CandidateSurvivesFor.even_probe_forces_bit10 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (5 + s) =
      !(rawWave (zeroTop (relCarrier a n) (5 + s)) (10 + 2 * s) (2 * n + 10 + s)) := by
  have hEven := hSurv.rawWave_even_probe10 s
  have hCol : 10 + 2 * s = 2 * (5 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (5 + s) (by omega) (2 * n + 10 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (5 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (5 + s)) (2 * (5 + s)) (2 * n + 10 + s) <;>
  decide

theorem ValidPeriodicCol.eval_at_progression10 {{v : Nat → Bool}} {{delta p : Nat}}
    {{trans : List Bool}} {{per : PTree}}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 10 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 10 + s) = evalPeriodicCol delta p trans per (2 * r + 10 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 10 + s = (2 * r + 10 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 10 + s = (2 * r + 10 + s) + q * (2 * M) := by omega
      _ = (2 * r + 10 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 10 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 10 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 10 + s)]

theorem bool_and5_eq_true {{a b c d e : Bool}} (h : (a && b && c && d && e) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

{gen_mod_forest_checker(32)}

structure ValidStageState10 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (8 + 2 * s) st.1
  hPrev : st.2 = u (4 + s)

def initD10Pair (b3 b4 : Bool) : ColPairState :=
  stepPair 9 false (stepPair 8 b4 (initD7Pair b3))

def initD10Full (b3 b4 : Bool) : StageState :=
  (initD10Pair b3 b4, b4)

theorem initD10Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b3 b4 : Bool) (hb3 : b3 = u 3) (hb4 : b4 = u 4) :
    ValidPeriodicPair u 8 (initD10Pair b3 b4) := by
  unfold initD10Pair
  have h67 : ValidPeriodicPair u 6 (initD7Pair b3) :=
    initD7Pair_valid u hu1 hu2 b3 hb3
  have h78 : ValidPeriodicPair u 7 (stepPair 8 b4 (initD7Pair b3)) :=
    stepPair_preserves_valid u 6 b4 (initD7Pair b3) (fun _ => hb4) h67
  exact stepPair_preserves_valid u 7 false (stepPair 8 b4 (initD7Pair b3)) (by omega) h78

theorem initD10Full_valid {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a n) :
    ValidStageState10 (relCarrier a n) 0 (initD10Full (relCarrier a n 3) (relCarrier a n 4)) :=
  ⟨initD10Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) (relCarrier a n 4) rfl rfl,
   rfl⟩

def advanceStageStatePair10 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 10 + 2 * s
  let dBase := 2 * r + 10 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (11 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair10 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let dBase := 2 * r + 10 + s
      let sEvenFalse := stepPair (10 + 2 * s) false st.1
      let bNext := !(evalPairCol1 (10 + 2 * s) sEvenFalse dBase)
      let sOdd := stepPair (11 + 2 * s) false (flipPairCol1 bNext sEvenFalse)
      decide (10 + 2 * s ≤ dBase) && decide (11 + 2 * s ≤ dBase) &&
      ((2 * M) % sEvenFalse.1 == 0) && ((2 * M) % sOdd.1 == 0) &&
      (evalPairCol1 (11 + 2 * s) sOdd dBase == false)
  | .gmCollision =>
      let deltaEven := 10 + 2 * s
      let dBase := 2 * r + 10 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid10 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (8 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (5 + s)) (9 + 2 * s) (stepPair (10 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (5 + s)) (8 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 5 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (5 + s)) (8 + 2 * s) false pair
    (fun _ => by
      have hDiv : (8 + 2 * s + 2) / 2 = 5 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 8 + 2 * s + 1 = 9 + 2 * s := by omega
  have hEq2 : 8 + 2 * s + 2 = 10 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext10 {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (8 + 2 * s) pair)
    (hBase : 10 + 2 * s ≤ 2 * r + 10 + s)
    (hDiv : (2 * M) % (stepPair (10 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false pair) (2 * r + 10 + s)) =
      relCarrier a (r + q * M) (5 + s) := by
  have hFalsePair := sEvenFalse_valid10 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 9 + 2 * s + 1 = 10 + 2 * s)
  have hEval := hCol1.eval_at_progression10 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit10 s).symm

theorem advanceStageStatePair10_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState10 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair10 s M r st = some st') :
    ValidStageState10 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair10 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 10 + 2 * s ≤ 2 * r + 10 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext10 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid10 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (9 + 2 * s)
          (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (5 + s) - 1 = 9 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (5 + s) (by omega) bNext hbNext
          (stepPair (10 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (9 + 2 * s) false
        (flipPairCol1 bNext (stepPair (10 + 2 * s) false st.1)) (by omega) hFlip
      have hEq1 : 9 + 2 * s + 1 = 8 + 2 * (s + 1) := by omega
      have hEq2 : 9 + 2 * s + 2 = 11 + 2 * s := by omega
      rw [hEq1, hEq2] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 4 + (s + 1) = 5 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair10_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState10 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair10 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair10 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and5_eq_true hTerm
      have hBaseE : 10 + 2 * s ≤ 2 * r + 10 + s := of_decide_eq_true hSplit.1
      have hBaseO : 11 + 2 * s ≤ 2 * r + 10 + s := of_decide_eq_true hSplit.2.1
      have hDivE : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 :=
        of_decide_eq_true hSplit.2.2.1
      have hDivO : (2 * M) % (stepPair (11 + 2 * s) false
          (flipPairCol1 (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s))
            (stepPair (10 + 2 * s) false st.1))).1 = 0 :=
        of_decide_eq_true hSplit.2.2.2.1
      have hEvalFalse : evalPairCol1 (11 + 2 * s)
          (stepPair (11 + 2 * s) false
            (flipPairCol1 (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s))
              (stepPair (10 + 2 * s) false st.1))) (2 * r + 10 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2.2.2
      have hbNext : (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s)) =
          relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext10 hSurv st.1 hValid.pair hBaseE hDivE
      have hFalsePair := sEvenFalse_valid10 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (9 + 2 * s)
          (flipPairCol1 (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s))
            (stepPair (10 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (5 + s) - 1 = 9 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (5 + s) (by omega) _ hbNext
          (stepPair (10 + 2 * s) false st.1) hFalsePair
      have hOddPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (9 + 2 * s) false
        (flipPairCol1 (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s))
          (stepPair (10 + 2 * s) false st.1)) (by omega) hFlip
      have hEq10 : 9 + 2 * s + 1 = 10 + 2 * s := by omega
      have hEq11 : 9 + 2 * s + 2 = 11 + 2 * s := by omega
      rw [hEq10, hEq11] at hOddPair
      have hCol1 := hOddPair.col1_eq (by omega : 10 + 2 * s + 1 = 11 + 2 * s)
      have hEval := hCol1.eval_at_progression10 s r M q hBaseO hDivO
      have hTrue := hSurv.rawWave_odd_probe10 s
      have hEvalFalse2 : evalPeriodicCol (11 + 2 * s) _ _ _ (2 * r + 10 + s) = false := hEvalFalse
      rw [hEval, hEvalFalse2] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair10 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 10 + 2 * s ≤ 2 * r + 10 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (10 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (10 + 2 * s) (stepPair (10 + 2 * s) false st.1) (2 * r + 10 + s)) =
          relCarrier a (r + q * M) (5 + s) :=
        even_probe_forces_bNext10 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm10 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf10 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair10 k M r st with
      | some st' => runStagesToLeaf10 M r rem (k + 1) st'
      | none => none

def checkLeafSemD10 (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf10 M r s 0 (initD10Full b3 b4) with
  | some st => checkTerminalStageStatePair10 s M r reason st
  | none => false

theorem runStagesToLeaf10_sound {{a : Nat → Bool}} {{M r q : Nat}}
    (hSurv : Delta10CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState10 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf10 M r rem k st = some stFinal →
      ValidStageState10 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf10] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf10] at hRun
      cases hAdv : advanceStageStatePair10 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair10_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf10_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

theorem checkLeafSemD10_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD10 b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta10SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason hLeaf q ⟨a, hSurv, hb3, hb4⟩
  unfold checkLeafSemD10 at hLeaf
  cases hRun : runStagesToLeaf10 M r s 0 (initD10Full b3 b4) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState10 (relCarrier a (r + q * M)) 0 (initD10Full b3 b4) := by
        rw [← hb3, ← hb4]
        exact initD10Full_valid hSurv
      have hFinal0 := runStagesToLeaf10_sound hSurv s 0 (initD10Full b3 b4) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair10_sound hSurv reason stFinal hFinal0 hLeaf

def checkLeafSemD10Lift (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD10 b3 b4 s M r reason ||
  (decide (r < 2) && checkLeafSemD10 b3 b4 s M (r + M) reason)

theorem checkLeafSemD10Lift_sound :
    ∀ (b3 b4 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD10Lift b3 b4 s M r reason = true →
      ∀ q : Nat, ¬ Delta10SliceSurvivesBranch b3 b4 (r + q * M) := by
  intro b3 b4 s M r reason h q hSurv
  by_cases h1 : checkLeafSemD10 b3 b4 s M r reason = true
  · exact checkLeafSemD10_sound b3 b4 s M r reason h1 q hSurv
  · have hor : checkLeafSemD10 b3 b4 s M r reason = true ∨
        (decide (r < 2) && checkLeafSemD10 b3 b4 s M (r + M) reason) = true := by
      unfold checkLeafSemD10Lift at h
      cases hc : checkLeafSemD10 b3 b4 s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r < 2) && checkLeafSemD10 b3 b4 s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r < 2) && checkLeafSemD10 b3 b4 s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r < 2 := of_decide_eq_true hAnd.1
    cases q with
    | zero =>
        obtain ⟨a, hCand, -, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp only [Nat.zero_mul, Nat.add_zero] at h2le
        omega
    | succ q' =>
        have hLift := checkLeafSemD10_sound b3 b4 s M (r + M) reason hAnd.2 q'
        have hEq : r + (q' + 1) * M = (r + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

set_option maxRecDepth 200000
set_option maxHeartbeats 0

{br_joined}

theorem delta10_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta10SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb3 : relCarrier a n 3 <;> cases hb4 : relCarrier a n 4
  · exact delta10_branch_FF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta10_branch_FT_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · exact delta10_branch_TF_complete_exclusion n ⟨a, hSurv, hb3, hb4⟩
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction

theorem delta10_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta10CandidateSurvivesFor a n :=
  fun hSurv => delta10_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression10
#print axioms reusable_slice_certificate_sound_mod32
#print axioms initD10Full_valid
#print axioms checkLeafSemD10_sound
#print axioms checkLeafSemD10Lift_sound
#print axioms delta10_forestFF_sem_valid
#print axioms delta10_forestFT_sem_valid
#print axioms delta10_forestTF_sem_valid
#print axioms delta10_slice_complete_exclusion
#print axioms delta10_branch_a_complete_exclusion

end WolframRule30CertificateSoundness
"""
    return header + "\n" + shared_core + "\n" + sec10


def build_delta11_file(shared_core: str) -> str:
    rows = list(csv.DictReader((OUTLINES / "delta11_bfs_rows.csv").open(encoding="utf-8")))
    branches = [
        ("10000", "FFF", "false false false"),
        ("10001", "FFT", "false false true"),
        ("10010", "FTF", "false true false"),
        ("10100", "TFF", "true false false"),
        ("10101", "TFT", "true false true"),
    ]
    br_blocks = []
    for pref, tag, bargs in branches:
        blk, _ = gen_branch_trees_and_theorems(11, 64, rows, 5, pref, tag, bargs)
        br_blocks.append(blk)

    br_joined = "\n".join(br_blocks)
    header = """/-!
# Rule 30 `Δ = 11` Slice Certificate Checker (`M = 2 * n + 11`, 1,367 Rows, 5 Golden-Mean Branches)
Pure Lean 4 Core Prelude (`leanprover/lean4:v4.35.0`, Zero External Dependencies, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`).
-/
"""
    sec11 = f"""
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §10. `Δ = 11` Port: Five-Branch Initialization (`10000`..`10101`), Stage Machine, Mod-64 Forest
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

structure Delta11CandidateSurvivesFor (a : Nat → Bool) (n : Nat) : Prop where
  hBranchA : 2 ≤ n
  hLeadZero : ∀ i < n, a i = false
  hFirstOne : a n = true
  hSecondZero : a (n + 1) = false
  hGoldenMean : ∀ i : Nat, (a i && a (i + 1)) = false
  hBoundary : ∀ s : Nat,
    subDiag a (2 * n + 11) 0 s = true ∧
    subDiag a (2 * n + 11) 1 s = true

def Delta11SliceSurvives (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta11CandidateSurvivesFor a n

def Delta11SliceSurvivesBranch (b3 b4 b5 : Bool) (n : Nat) : Prop :=
  ∃ a : Nat → Bool, Delta11CandidateSurvivesFor a n ∧
    relCarrier a n 3 = b3 ∧ relCarrier a n 4 = b4 ∧ relCarrier a n 5 = b5

theorem Delta11CandidateSurvivesFor.relCarrier_one {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    relCarrier a n 1 = true :=
  hSurv.hFirstOne

theorem Delta11CandidateSurvivesFor.relCarrier_two {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    relCarrier a n 2 = false :=
  hSurv.hSecondZero

theorem Delta11CandidateSurvivesFor.relCarrier_gm34 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    (relCarrier a n 3 && relCarrier a n 4) = false := by
  dsimp [relCarrier]
  have hIdx : n + 3 = (n + 2) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 2)

theorem Delta11CandidateSurvivesFor.relCarrier_gm45 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    (relCarrier a n 4 && relCarrier a n 5) = false := by
  dsimp [relCarrier]
  have hIdx : n + 4 = (n + 3) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + 3)

theorem Delta11CandidateSurvivesFor.relCarrier_gm11 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    (relCarrier a n (5 + s) && relCarrier a n (6 + s)) = false := by
  have h1 : 5 + s = (s + 4) + 1 := by omega
  have h2 : 6 + s = (s + 5) + 1 := by omega
  rw [h1, h2]
  dsimp [relCarrier]
  have hIdx : n + (s + 5) = (n + (s + 4)) + 1 := by omega
  rw [hIdx]
  exact hSurv.hGoldenMean (n + (s + 4))

theorem Delta11CandidateSurvivesFor.rawWave_odd_probe11 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (11 + 2 * s) (2 * n + 11 + s) = true := by
  have h1 := (hSurv.hBoundary s).1
  unfold subDiag at h1
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (11 + 2 * s) (2 * n + 11 + s) (s + 0) (by omega)] at h1
  exact h1

theorem Delta11CandidateSurvivesFor.rawWave_even_probe11 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    rawWave (relCarrier a n) (12 + 2 * s) (2 * n + 11 + s) = true := by
  have h2 := (hSurv.hBoundary s).2
  unfold subDiag at h2
  rw [reconLeft_eq_rawWave a n hSurv.hLeadZero (12 + 2 * s) (2 * n + 11 + s) (s + 1) (by omega)] at h2
  exact h2

theorem Delta11CandidateSurvivesFor.even_probe_forces_bit11 {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) (s : Nat) :
    relCarrier a n (6 + s) =
      !(rawWave (zeroTop (relCarrier a n) (6 + s)) (12 + 2 * s) (2 * n + 11 + s)) := by
  have hEven := hSurv.rawWave_even_probe11 s
  have hCol : 12 + 2 * s = 2 * (6 + s) := by omega
  rw [hCol] at hEven ⊢
  have hXor := rawWave_even_col_top_bit_xor (relCarrier a n) (6 + s) (by omega) (2 * n + 11 + s) (by omega)
  rw [hXor] at hEven
  revert hEven
  cases relCarrier a n (6 + s) <;>
  cases rawWave (zeroTop (relCarrier a n) (6 + s)) (2 * (6 + s)) (2 * n + 11 + s) <;>
  decide

theorem ValidPeriodicCol.eval_at_progression11 {{v : Nat → Bool}} {{delta p : Nat}}
    {{trans : List Bool}} {{per : PTree}}
    (hValid : ValidPeriodicCol v delta p trans per)
    (s r M q : Nat)
    (hBase : delta ≤ 2 * r + 11 + s)
    (hDiv : (2 * M) % p = 0) :
    rawWave v delta (2 * (r + q * M) + 11 + s) = evalPeriodicCol delta p trans per (2 * r + 11 + s) := by
  have hMul : 2 * (r + q * M) = 2 * r + q * (2 * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc]
  have hSplit : 2 * (r + q * M) + 11 + s = (2 * r + 11 + s) + (q * ((2 * M) / p)) * p := by
    have hExact : ((2 * M) / p) * p = 2 * M := mul_div_exact_of_mod_eq_zero hDiv
    calc
      2 * (r + q * M) + 11 + s = (2 * r + 11 + s) + q * (2 * M) := by omega
      _ = (2 * r + 11 + s) + q * (((2 * M) / p) * p) := by rw [hExact]
      _ = (2 * r + 11 + s) + (q * ((2 * M) / p)) * p := by rw [Nat.mul_assoc]
  rw [hSplit, hValid.periodic_mul (2 * r + 11 + s) hBase (q * ((2 * M) / p)),
      evalPeriodicCol_eq_rawWave hValid (2 * r + 11 + s)]

{gen_mod_forest_checker(64)}

structure ValidStageState11 (u : Nat → Bool) (s : Nat) (st : StageState) : Prop where
  pair : ValidPeriodicPair u (10 + 2 * s) st.1
  hPrev : st.2 = u (5 + s)

def initD11Pair (b3 b4 b5 : Bool) : ColPairState :=
  stepPair 11 false (stepPair 10 b5 (stepPair 9 false (stepPair 8 b4 (initD7Pair b3))))

def initD11Full (b3 b4 b5 : Bool) : StageState :=
  (initD11Pair b3 b4 b5, b5)

theorem stepPair_preserves_valid' {{u : Nat → Bool}} {{delta delta1 delta2 : Nat}}
    {{topBit : Bool}} {{s : ColPairState}}
    (h1 : delta + 1 = delta1) (h2 : delta + 2 = delta2)
    (hTop : delta2 % 2 = 0 → topBit = u (delta2 / 2))
    (hValid : ValidPeriodicPair u delta s) :
    ValidPeriodicPair u delta1 (stepPair delta2 topBit s) := by
  subst h1; subst h2
  exact stepPair_preserves_valid u delta topBit s hTop hValid

theorem initD11Pair_valid (u : Nat → Bool) (hu1 : u 1 = true) (hu2 : u 2 = false)
    (b3 b4 b5 : Bool) (hb3 : b3 = u 3) (hb4 : b4 = u 4) (hb5 : b5 = u 5) :
    ValidPeriodicPair u 10 (initD11Pair b3 b4 b5) :=
  stepPair_preserves_valid' rfl rfl (fun h => absurd h (by decide))
    (stepPair_preserves_valid' rfl rfl (fun _ => hb5)
      (stepPair_preserves_valid' rfl rfl (fun h => absurd h (by decide))
        (stepPair_preserves_valid' rfl rfl (fun _ => hb4)
          (initD7Pair_valid u hu1 hu2 b3 hb3))))

theorem mk_validStageState11 (u : Nat → Bool) (pair : ColPairState) (b5 : Bool)
    (hPair : ValidPeriodicPair u 10 pair) (hb5 : b5 = u 5) :
    ValidStageState11 u 0 (pair, b5) :=
  ⟨hPair, hb5⟩

theorem initD11Full_valid {{a : Nat → Bool}} {{n : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a n) :
    ValidStageState11 (relCarrier a n) 0 (initD11Full (relCarrier a n 3) (relCarrier a n 4) (relCarrier a n 5)) :=
  mk_validStageState11 (relCarrier a n) _ _
    (initD11Pair_valid (relCarrier a n) hSurv.relCarrier_one hSurv.relCarrier_two
      (relCarrier a n 3) (relCarrier a n 4) (relCarrier a n 5) rfl rfl rfl)
    rfl

def advanceStageStatePair11 (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 12 + 2 * s
  let dBase := 2 * r + 11 + s
  let sEvenFalse := stepPair deltaEven false st.1
  if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
    let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
    if !(st.2 && bNext) then
      let sEvenTrue := flipPairCol1 bNext sEvenFalse
      let sNext := stepPair (13 + 2 * s) false sEvenTrue
      some (sNext, bNext)
    else
      none
  else
    none

def checkTerminalStageStatePair11 (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 11 + 2 * s
      let dBase := 2 * r + 11 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 12 + 2 * s
      let dBase := 2 * r + 11 + s
      let sEvenFalse := stepPair deltaEven false st.1
      let bNext := !(evalPairCol1 deltaEven sEvenFalse dBase)
      decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
      st.2 && bNext

theorem sEvenFalse_valid11 (u : Nat → Bool) (s : Nat) (pair : ColPairState)
    (hPair : ValidPeriodicPair u (10 + 2 * s) pair) :
    ValidPeriodicPair (zeroTop u (6 + s)) (11 + 2 * s) (stepPair (12 + 2 * s) false pair) := by
  have hPair0 : ValidPeriodicPair (zeroTop u (6 + s)) (10 + 2 * s) pair := by
    apply hPair.congr_carrier
    intro k _hk1 hk2
    have hNe : k ≠ 6 + s := by omega
    simp [zeroTop, hNe]
  have hStep := stepPair_preserves_valid (zeroTop u (6 + s)) (10 + 2 * s) false pair
    (fun _ => by
      have hDiv : (10 + 2 * s + 2) / 2 = 6 + s := by omega
      rw [hDiv]
      simp [zeroTop])
    hPair0
  have hEq1 : 10 + 2 * s + 1 = 11 + 2 * s := by omega
  have hEq2 : 10 + 2 * s + 2 = 12 + 2 * s := by omega
  rw [hEq1, hEq2] at hStep
  exact hStep

theorem even_probe_forces_bNext11 {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (pair : ColPairState)
    (hPair : ValidPeriodicPair (relCarrier a (r + q * M)) (10 + 2 * s) pair)
    (hBase : 12 + 2 * s ≤ 2 * r + 11 + s)
    (hDiv : (2 * M) % (stepPair (12 + 2 * s) false pair).1 = 0) :
    (!evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false pair) (2 * r + 11 + s)) =
      relCarrier a (r + q * M) (6 + s) := by
  have hFalsePair := sEvenFalse_valid11 (relCarrier a (r + q * M)) s pair hPair
  have hCol1 := hFalsePair.col1_eq (by omega : 11 + 2 * s + 1 = 12 + 2 * s)
  have hEval := hCol1.eval_at_progression11 s r M q hBase hDiv
  unfold evalPairCol1
  rw [← hEval]
  exact (hSurv.even_probe_forces_bit11 s).symm

theorem advanceStageStatePair11_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair11 s M r st = some st') :
    ValidStageState11 (relCarrier a (r + q * M)) (s + 1) st' := by
  unfold advanceStageStatePair11 at hAdv
  dsimp only at hAdv
  split at hAdv
  · rename_i hCond1
    split at hAdv
    · injection hAdv with hSt'
      subst hSt'
      have hSplit1 := bool_and2_eq_true hCond1
      have hBase : 12 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit1.1
      have hDiv : (2 * M) % (stepPair (12 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit1.2
      let bNext := !(evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false st.1) (2 * r + 11 + s))
      have hbNext : bNext = relCarrier a (r + q * M) (6 + s) :=
        even_probe_forces_bNext11 hSurv st.1 hValid.pair hBase hDiv
      have hFalsePair := sEvenFalse_valid11 (relCarrier a (r + q * M)) s st.1 hValid.pair
      have hFlip : ValidPeriodicPair (relCarrier a (r + q * M)) (11 + 2 * s)
          (flipPairCol1 bNext (stepPair (12 + 2 * s) false st.1)) := by
        have hEqOdd : 2 * (6 + s) - 1 = 11 + 2 * s := by omega
        rw [← hEqOdd] at hFalsePair ⊢
        exact flipPairCol1_valid (relCarrier a (r + q * M)) (6 + s) (by omega) bNext hbNext
          (stepPair (12 + 2 * s) false st.1) hFalsePair
      have hNextPair := stepPair_preserves_valid (relCarrier a (r + q * M)) (11 + 2 * s) false
        (flipPairCol1 bNext (stepPair (12 + 2 * s) false st.1)) (by omega) hFlip
      have hEq1 : 11 + 2 * s + 1 = 10 + 2 * (s + 1) := by omega
      have hEq2 : 11 + 2 * s + 2 = 13 + 2 * s := by omega
      rw [hEq1, hEq2] at hNextPair
      refine ⟨hNextPair, ?_⟩
      dsimp only
      have hIdx : 5 + (s + 1) = 6 + s := by omega
      rw [hIdx]
      exact hbNext
    · contradiction
  · contradiction

theorem checkTerminalStageStatePair11_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair11 s M r reason st = true) :
    False := by
  cases reason with
  | oddProbe =>
      unfold checkTerminalStageStatePair11 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and3_eq_true hTerm
      have hBase : 11 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % st.1.1 = 0 := of_decide_eq_true hSplit.2.1
      have hEvalFalse : evalPairCol1 (11 + 2 * s) st.1 (2 * r + 11 + s) = false :=
        bool_eq_false_of_beq _ hSplit.2.2
      have hCol1 := hValid.pair.col1_eq (by omega : 10 + 2 * s + 1 = 11 + 2 * s)
      have hEval := hCol1.eval_at_progression11 s r M q hBase hDiv
      have hTrue := hSurv.rawWave_odd_probe11 s
      unfold evalPairCol1 at hEvalFalse
      rw [hEval, hEvalFalse] at hTrue
      contradiction
  | gmCollision =>
      unfold checkTerminalStageStatePair11 at hTerm
      dsimp only at hTerm
      have hSplit := bool_and4_eq_true _ _ _ _ hTerm
      have hBase : 12 + 2 * s ≤ 2 * r + 11 + s := of_decide_eq_true hSplit.1
      have hDiv : (2 * M) % (stepPair (12 + 2 * s) false st.1).1 = 0 := of_decide_eq_true hSplit.2.1
      have hbNext : (!evalPairCol1 (12 + 2 * s) (stepPair (12 + 2 * s) false st.1) (2 * r + 11 + s)) =
          relCarrier a (r + q * M) (6 + s) :=
        even_probe_forces_bNext11 hSurv st.1 hValid.pair hBase hDiv
      have hGM := hSurv.relCarrier_gm11 s
      rw [← hValid.hPrev, ← hbNext, hSplit.2.2.1, hSplit.2.2.2] at hGM
      contradiction

def runStagesToLeaf11 (M r : Nat) : Nat → Nat → StageState → Option StageState
  | 0, _, st => some st
  | rem + 1, k, st =>
      match advanceStageStatePair11 k M r st with
      | some st' => runStagesToLeaf11 M r rem (k + 1) st'
      | none => none

def checkLeafSemD11 (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  match runStagesToLeaf11 M r s 0 (initD11Full b3 b4 b5) with
  | some st => checkTerminalStageStatePair11 s M r reason st
  | none => false

theorem runStagesToLeaf11_sound {{a : Nat → Bool}} {{M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M)) :
    ∀ (rem k : Nat) (st stFinal : StageState),
      ValidStageState11 (relCarrier a (r + q * M)) k st →
      runStagesToLeaf11 M r rem k st = some stFinal →
      ValidStageState11 (relCarrier a (r + q * M)) (k + rem) stFinal
  | 0, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf11] at hRun
      injection hRun with hEq
      subst hEq
      have hAdd : k + 0 = k := by omega
      rw [hAdd]
      exact hValid
  | rem + 1, k, st, stFinal, hValid, hRun => by
      dsimp only [runStagesToLeaf11] at hRun
      cases hAdv : advanceStageStatePair11 k M r st with
      | none =>
          rw [hAdv] at hRun
          contradiction
      | some st' =>
          rw [hAdv] at hRun
          have hValid' := advanceStageStatePair11_sound hSurv st st' hValid hAdv
          have ih := runStagesToLeaf11_sound hSurv rem (k + 1) st' stFinal hValid' hRun
          have hAdd : (k + 1) + rem = k + (rem + 1) := by omega
          rw [hAdd] at ih
          exact ih

theorem checkLeafSemD11_sound :
    ∀ (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD11 b3 b4 b5 s M r reason = true →
      ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (r + q * M) := by
  intro b3 b4 b5 s M r reason hLeaf q ⟨a, hSurv, hb3, hb4, hb5⟩
  unfold checkLeafSemD11 at hLeaf
  cases hRun : runStagesToLeaf11 M r s 0 (initD11Full b3 b4 b5) with
  | none =>
      rw [hRun] at hLeaf
      contradiction
  | some stFinal =>
      rw [hRun] at hLeaf
      have hInit : ValidStageState11 (relCarrier a (r + q * M)) 0 (initD11Full b3 b4 b5) := by
        rw [← hb3, ← hb4, ← hb5]
        exact initD11Full_valid hSurv
      have hFinal0 := runStagesToLeaf11_sound hSurv s 0 (initD11Full b3 b4 b5) stFinal hInit hRun
      have hZeroAdd : 0 + s = s := by omega
      rw [hZeroAdd] at hFinal0
      exact checkTerminalStageStatePair11_sound hSurv reason stFinal hFinal0 hLeaf

def checkLeafSemD11Lift (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason) : Bool :=
  checkLeafSemD11 b3 b4 b5 s M r reason ||
  (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason)

theorem checkLeafSemD11Lift_sound :
    ∀ (b3 b4 b5 : Bool) (s M r : Nat) (reason : TerminalReason),
      checkLeafSemD11Lift b3 b4 b5 s M r reason = true →
      ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (r + q * M) := by
  intro b3 b4 b5 s M r reason h q hSurv
  by_cases h1 : checkLeafSemD11 b3 b4 b5 s M r reason = true
  · exact checkLeafSemD11_sound b3 b4 b5 s M r reason h1 q hSurv
  · have hor : checkLeafSemD11 b3 b4 b5 s M r reason = true ∨
        (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) = true := by
      unfold checkLeafSemD11Lift at h
      cases hc : checkLeafSemD11 b3 b4 b5 s M r reason with
      | true => exact Or.inl rfl
      | false =>
          cases hd : (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) with
          | true => exact Or.inr rfl
          | false =>
              rw [hc, hd] at h
              simp at h
    have h2 : (decide (r < 2) && checkLeafSemD11 b3 b4 b5 s M (r + M) reason) = true := by
      cases hor with
      | inl hA => exact absurd hA h1
      | inr hB => exact hB
    have hAnd := bool_and2_eq_true h2
    have hr : r < 2 := of_decide_eq_true hAnd.1
    cases q with
    | zero =>
        obtain ⟨a, hCand, -, -, -⟩ := hSurv
        have h2le := hCand.hBranchA
        simp only [Nat.zero_mul, Nat.add_zero] at h2le
        omega
    | succ q' =>
        have hLift := checkLeafSemD11_sound b3 b4 b5 s M (r + M) reason hAnd.2 q'
        have hEq : r + (q' + 1) * M = (r + M) + q' * M := by
          rw [Nat.succ_mul]
          omega
        rw [hEq] at hSurv
        exact hLift hSurv

def effRes11 (M r : Nat) : Nat :=
  if decide (r < 2) then r + M else r

theorem effRes11_decomp {{a : Nat → Bool}} {{M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M)) :
    ∃ q' : Nat, r + q * M = effRes11 M r + q' * M := by
  unfold effRes11
  by_cases hr : r < 2
  · simp only [hr, decide_true, ↓reduceIte]
    have h2 : 2 ≤ r + q * M := hSurv.hBranchA
    cases q with
    | zero => simp at h2; omega
    | succ q' =>
        refine ⟨q', ?_⟩
        rw [Nat.add_comm q' 1, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨q, rfl⟩

def advanceStageStatePair11Lift (s M r : Nat) (st : StageState) : Option StageState :=
  advanceStageStatePair11 s M (effRes11 M r) st

def checkTerminalStageStatePair11Lift (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  checkTerminalStageStatePair11 s M (effRes11 M r) reason st

theorem advanceStageStatePair11Lift_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (st st' : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hAdv : advanceStageStatePair11Lift s M r st = some st') :
    ValidStageState11 (relCarrier a (r + q * M)) (s + 1) st' := by
  rcases effRes11_decomp hSurv with ⟨q', hEqN⟩
  rw [hEqN] at hSurv hValid ⊢
  exact advanceStageStatePair11_sound hSurv st st' hValid hAdv

theorem checkTerminalStageStatePair11Lift_sound {{a : Nat → Bool}} {{s M r q : Nat}}
    (hSurv : Delta11CandidateSurvivesFor a (r + q * M))
    (reason : TerminalReason) (st : StageState)
    (hValid : ValidStageState11 (relCarrier a (r + q * M)) s st)
    (hTerm : checkTerminalStageStatePair11Lift s M r reason st = true) :
    False := by
  rcases effRes11_decomp hSurv with ⟨q', hEqN⟩
  rw [hEqN] at hSurv hValid
  exact checkTerminalStageStatePair11_sound hSurv reason st hValid hTerm

def SurvivesAt11 (a : Nat → Bool) (s : Nat) (st : StageState) (n : Nat) : Prop :=
  Delta11CandidateSurvivesFor a n ∧ ValidStageState11 (relCarrier a n) s st

def checkCertTreeTopDown11 : CertTree → Nat → Nat → Nat → StageState → Bool
  | .leaf s M r reason, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      checkTerminalStageStatePair11Lift s M r reason st
  | .step1 s M r c, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' => checkCertTreeTopDown11 c (s + 1) M r st'
      | none => false
  | .split2 s M r c0 c1, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' =>
          checkCertTreeTopDown11 c0 (s + 1) (2 * M) r st' &&
          checkCertTreeTopDown11 c1 (s + 1) (2 * M) (r + M) st'
      | none => false
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11Lift s M r st with
      | some st' =>
          checkCertTreeTopDown11 c0 (s + 1) (4 * M) r st' &&
          checkCertTreeTopDown11 c1 (s + 1) (4 * M) (r + M) st' &&
          checkCertTreeTopDown11 c2 (s + 1) (4 * M) (r + 2 * M) st' &&
          checkCertTreeTopDown11 c3 (s + 1) (4 * M) (r + 3 * M) st'
      | none => false

theorem checkCertTreeTopDown11_sound (a : Nat → Bool) :
    ∀ (t : CertTree) (expS expM expR : Nat) (st : StageState),
      checkCertTreeTopDown11 t expS expM expR st = true →
      ∀ q : Nat, ¬ SurvivesAt11 a expS st (expR + q * expM)
  | .leaf s M r reason, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      intro q ⟨hSurv, hValid⟩
      exact checkTerminalStageStatePair11Lift_sound hSurv reason st hValid hSplit.2.2.2
  | .step1 s M r c, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have ih := checkCertTreeTopDown11_sound a c (s + 1) M r st' hMatch
          intro q ⟨hSurv, hValid⟩
          exact ih q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩
  | .split2 s M r c0 c1, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have hCh := bool_and2_eq_true hMatch
          have ih0 := checkCertTreeTopDown11_sound a c0 (s + 1) (2 * M) r st' hCh.1
          have ih1 := checkCertTreeTopDown11_sound a c1 (s + 1) (2 * M) (r + M) st' hCh.2
          have hNext := residueLift_dyadic_sound (SurvivesAt11 a (s + 1) st') M r ih0 ih1
          intro q ⟨hSurv, hValid⟩
          exact hNext q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st, hOk => by
      unfold checkCertTreeTopDown11 at hOk
      have hSplit := bool_and4_eq_true _ _ _ _ hOk
      have hS : s = expS := of_decide_eq_true hSplit.1
      have hM : M = expM := of_decide_eq_true hSplit.2.1
      have hR : r = expR := of_decide_eq_true hSplit.2.2.1
      subst hS; subst hM; subst hR
      have hMatch := hSplit.2.2.2
      cases hAdv : advanceStageStatePair11Lift s M r st with
      | none => rw [hAdv] at hMatch; contradiction
      | some st' =>
          rw [hAdv] at hMatch
          have hCh := bool_and4_eq_true _ _ _ _ hMatch
          have ih0 := checkCertTreeTopDown11_sound a c0 (s + 1) (4 * M) r st' hCh.1
          have ih1 := checkCertTreeTopDown11_sound a c1 (s + 1) (4 * M) (r + M) st' hCh.2.1
          have ih2 := checkCertTreeTopDown11_sound a c2 (s + 1) (4 * M) (r + 2 * M) st' hCh.2.2.1
          have ih3 := checkCertTreeTopDown11_sound a c3 (s + 1) (4 * M) (r + 3 * M) st' hCh.2.2.2
          have hNext := residueLift_quad_sound (SurvivesAt11 a (s + 1) st') M r ih0 ih1 ih2 ih3
          intro q ⟨hSurv, hValid⟩
          exact hNext q ⟨hSurv, advanceStageStatePair11Lift_sound hSurv st st' hValid hAdv⟩

def withNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem withNat_eq (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withBool (b : Bool) (k : Bool → α) : α :=
  match b with
  | false => k false
  | true => k true

theorem withBool_eq (b : Bool) (k : Bool → α) : withBool b k = k b := by
  cases b <;> rfl

def withPTreeHead (t : PTree) (k : PTree → α) : α :=
  match t with
  | .leaf false => k (.leaf false)
  | .leaf true => k (.leaf true)
  | .node l r => k (.node l r)

theorem withPTreeHead_eq (t : PTree) (k : PTree → α) : withPTreeHead t k = k t := by
  cases t with
  | leaf b => cases b <;> rfl
  | node l r => rfl

def normList : List Bool → List Bool
  | [] => []
  | false :: bs =>
      match normList bs with
      | [] => [false]
      | b2 :: bs2 => false :: b2 :: bs2
  | true :: bs =>
      match normList bs with
      | [] => [true]
      | b2 :: bs2 => true :: b2 :: bs2

theorem normList_eq : ∀ l : List Bool, normList l = l
  | [] => rfl
  | false :: bs => by
      dsimp [normList]
      rw [normList_eq bs]
      cases bs <;> rfl
  | true :: bs => by
      dsimp [normList]
      rw [normList_eq bs]
      cases bs <;> rfl

def withList (l : List Bool) (k : List Bool → α) : α :=
  match normList l with
  | [] => k []
  | b :: bs => k (b :: bs)

theorem withList_eq (l : List Bool) (k : List Bool → α) : withList l k = k l := by
  unfold withList
  rw [normList_eq l]
  cases l <;> rfl

def negPTreeFast : PTree → PTree
  | .leaf true => .leaf false
  | .leaf false => .leaf true
  | .node l r =>
      withPTreeHead (negPTreeFast l) fun l' =>
        withPTreeHead (negPTreeFast r) fun r' =>
          .node l' r'

theorem negPTreeFast_eq : ∀ t : PTree, negPTreeFast t = negPTree t
  | .leaf true => rfl
  | .leaf false => rfl
  | .node l r => by
      dsimp [negPTreeFast, negPTree]
      rw [withPTreeHead_eq, withPTreeHead_eq, negPTreeFast_eq l, negPTreeFast_eq r]

def negListFast : List Bool → List Bool
  | [] => []
  | true :: bs => withList (negListFast bs) fun bs' => false :: bs'
  | false :: bs => withList (negListFast bs) fun bs' => true :: bs'

theorem negListFast_eq : ∀ l : List Bool, negListFast l = negList l
  | [] => rfl
  | true :: bs => by dsimp [negListFast, negList]; rw [withList_eq, negListFast_eq bs]
  | false :: bs => by dsimp [negListFast, negList]; rw [withList_eq, negListFast_eq bs]

def stepPeriodicColFast (delta2 p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree) :
    (Nat × List Bool × PTree × List Bool × PTree) :=
  let c0 := decide (delta2 % 2 = 0)
  let c1 := if delta2 % 2 = 1 then true else !topBit
  withList (stepAlignedList c1 trans1.tail trans0) fun transMid =>
    withBool (lastBool c1 transMid) fun accStart =>
      withList (c0 :: c1 :: transMid) fun trans2 =>
        match stepPTree accStart per1 per0 with
        | (rawPer2, accEnd) =>
            if accEnd == accStart then
              withPTreeHead rawPer2 fun rawPer2' =>
                (p, trans1, per1, trans2, rawPer2')
            else
              withNat (2 * p) fun p2 =>
                withPTreeHead (negPTreeFast rawPer2) fun negRawPer2 =>
                  (p2, trans1, PTree.node per1 per1, trans2, PTree.node rawPer2 negRawPer2)

theorem stepPeriodicColFast_eq (delta2 p : Nat) (topBit : Bool)
    (trans0 : List Bool) (per0 : PTree) (trans1 : List Bool) (per1 : PTree) :
    stepPeriodicColFast delta2 p topBit trans0 per0 trans1 per1 =
    stepPeriodicCol delta2 p topBit trans0 per0 trans1 per1 := by
  unfold stepPeriodicColFast stepPeriodicCol
  simp only [withList_eq, withBool_eq, withNat_eq, withPTreeHead_eq, negPTreeFast_eq]

def flipColFrom1Fast (b : Bool) (trans : List Bool) (per : PTree) : (List Bool × PTree) :=
  match b with
  | false => (trans, per)
  | true =>
      withPTreeHead (negPTreeFast per) fun negPer =>
        match trans with
        | [] => ([], negPer)
        | c0 :: rest =>
            withList (c0 :: negListFast rest) fun t1 => (t1, negPer)

theorem flipColFrom1Fast_eq (b : Bool) (trans : List Bool) (per : PTree) :
    flipColFrom1Fast b trans per = flipColFrom1 b trans per := by
  cases b with
  | false => rfl
  | true =>
      unfold flipColFrom1Fast flipColFrom1
      rw [withPTreeHead_eq, negPTreeFast_eq]
      cases trans with
      | nil => rfl
      | cons c0 rest => simp only [withList_eq, negListFast_eq]

def stepPairFast (delta2 : Nat) (topBit : Bool) (s : ColPairState) : ColPairState :=
  match s with
  | (p, t0, p0, t1, p1) => stepPeriodicColFast delta2 p topBit t0 p0 t1 p1

theorem stepPairFast_eq (delta2 : Nat) (topBit : Bool) (s : ColPairState) :
    stepPairFast delta2 topBit s = stepPair delta2 topBit s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  exact stepPeriodicColFast_eq delta2 p topBit t0 p0 t1 p1

def flipPairCol1Fast (b : Bool) (s : ColPairState) : ColPairState :=
  match s with
  | (p, t0, p0, t1, p1) =>
      match flipColFrom1Fast b t1 p1 with
      | (t1', p1') => (p, t0, p0, t1', p1')

theorem flipPairCol1Fast_eq (b : Bool) (s : ColPairState) :
    flipPairCol1Fast b s = flipPairCol1 b s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  unfold flipPairCol1Fast flipPairCol1
  dsimp only
  rw [flipColFrom1Fast_eq]

def withPair (s : ColPairState) (k : ColPairState → α) : α :=
  match s with
  | (p, t0, p0, t1, p1) => k (p, t0, p0, t1, p1)

theorem withPair_eq (s : ColPairState) (k : ColPairState → α) :
    withPair s k = k s := by
  rcases s with ⟨p, t0, p0, t1, p1⟩
  rfl

def initD7PairFast (b3 : Bool) : ColPairState :=
  stepPairFast 7 false (stepPairFast 6 b3
    (stepPairFast 5 false (stepPairFast 4 false
      (stepPairFast 3 false initPeriodicCols12Fixed))))

theorem initD7PairFast_eq (b3 : Bool) : initD7PairFast b3 = initD7Pair b3 := by
  unfold initD7PairFast initD7Pair
  simp only [stepPairFast_eq]

def initD11PairFast (b3 b4 b5 : Bool) : ColPairState :=
  stepPairFast 11 false (stepPairFast 10 b5 (stepPairFast 9 false (stepPairFast 8 b4 (initD7PairFast b3))))

theorem initD11PairFast_eq (b3 b4 b5 : Bool) : initD11PairFast b3 b4 b5 = initD11Pair b3 b4 b5 := by
  unfold initD11PairFast initD11Pair
  simp only [stepPairFast_eq, initD7PairFast_eq]

def initD11FullFast (b3 b4 b5 : Bool) : StageState :=
  withPair (initD11PairFast b3 b4 b5) fun p => (p, b5)

theorem initD11FullFast_eq (b3 b4 b5 : Bool) : initD11FullFast b3 b4 b5 = initD11Full b3 b4 b5 := by
  unfold initD11FullFast initD11Full
  rw [withPair_eq, initD11PairFast_eq]

def advanceStageStatePair11Fast (s M r : Nat) (st : StageState) : Option StageState :=
  let deltaEven := 12 + 2 * s
  let dBase := 2 * r + 11 + s
  withPair (stepPairFast deltaEven false st.1) fun sEvenFalse =>
    if decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) then
      withBool (!(evalPairCol1 deltaEven sEvenFalse dBase)) fun bNext =>
        if !(st.2 && bNext) then
          withPair (stepPairFast (13 + 2 * s) false (flipPairCol1Fast bNext sEvenFalse)) fun sNext =>
            some (sNext, bNext)
        else
          none
    else
      none

theorem advanceStageStatePair11Fast_eq (s M r : Nat) (st : StageState) :
    advanceStageStatePair11Fast s M r st = advanceStageStatePair11 s M r st := by
  unfold advanceStageStatePair11Fast advanceStageStatePair11
  simp only [withPair_eq, withBool_eq, stepPairFast_eq, flipPairCol1Fast_eq]

def advanceStageStatePair11LiftFast (s M r : Nat) (st : StageState) : Option StageState :=
  withNat (effRes11 M r) fun rEff =>
    advanceStageStatePair11Fast s M rEff st

theorem advanceStageStatePair11LiftFast_eq (s M r : Nat) (st : StageState) :
    advanceStageStatePair11LiftFast s M r st = advanceStageStatePair11Lift s M r st := by
  unfold advanceStageStatePair11LiftFast advanceStageStatePair11Lift
  rw [withNat_eq, advanceStageStatePair11Fast_eq]

def checkTerminalStageStatePair11Fast (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  match reason with
  | .oddProbe =>
      let deltaOdd := 11 + 2 * s
      let dBase := 2 * r + 11 + s
      decide (deltaOdd ≤ dBase) && ((2 * M) % st.1.1 == 0) &&
      (evalPairCol1 deltaOdd st.1 dBase == false)
  | .gmCollision =>
      let deltaEven := 12 + 2 * s
      let dBase := 2 * r + 11 + s
      withPair (stepPairFast deltaEven false st.1) fun sEvenFalse =>
        withBool (!(evalPairCol1 deltaEven sEvenFalse dBase)) fun bNext =>
          decide (deltaEven ≤ dBase) && ((2 * M) % sEvenFalse.1 == 0) &&
          st.2 && bNext

theorem checkTerminalStageStatePair11Fast_eq (s M r : Nat) (reason : TerminalReason) (st : StageState) :
    checkTerminalStageStatePair11Fast s M r reason st = checkTerminalStageStatePair11 s M r reason st := by
  cases reason <;>
  simp only [checkTerminalStageStatePair11Fast, checkTerminalStageStatePair11,
             withPair_eq, withBool_eq, stepPairFast_eq]

def checkTerminalStageStatePair11LiftFast (s M r : Nat) (reason : TerminalReason) (st : StageState) : Bool :=
  withNat (effRes11 M r) fun rEff =>
    checkTerminalStageStatePair11Fast s M rEff reason st

theorem checkTerminalStageStatePair11LiftFast_eq (s M r : Nat) (reason : TerminalReason) (st : StageState) :
    checkTerminalStageStatePair11LiftFast s M r reason st = checkTerminalStageStatePair11Lift s M r reason st := by
  unfold checkTerminalStageStatePair11LiftFast checkTerminalStageStatePair11Lift
  rw [withNat_eq, checkTerminalStageStatePair11Fast_eq]

def checkCertTreeTopDown11Fast : CertTree → Nat → Nat → Nat → StageState → Bool
  | .leaf s M r reason, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      checkTerminalStageStatePair11LiftFast s M r reason st
  | .step1 s M r c, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' => checkCertTreeTopDown11Fast c (s + 1) M r st'
      | none => false
  | .split2 s M r c0 c1, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' =>
          withNat (2 * M) fun M2 =>
            withNat (r + M) fun r1 =>
              checkCertTreeTopDown11Fast c0 (s + 1) M2 r st' &&
              checkCertTreeTopDown11Fast c1 (s + 1) M2 r1 st'
      | none => false
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st =>
      (s == expS) && (M == expM) && (r == expR) &&
      match advanceStageStatePair11LiftFast s M r st with
      | some st' =>
          withNat (4 * M) fun M4 =>
            checkCertTreeTopDown11Fast c0 (s + 1) M4 r st' &&
            checkCertTreeTopDown11Fast c1 (s + 1) M4 (r + M) st' &&
            checkCertTreeTopDown11Fast c2 (s + 1) M4 (r + 2 * M) st' &&
            checkCertTreeTopDown11Fast c3 (s + 1) M4 (r + 3 * M) st'
      | none => false

theorem checkCertTreeTopDown11Fast_eq :
    ∀ (t : CertTree) (expS expM expR : Nat) (st : StageState),
      checkCertTreeTopDown11Fast t expS expM expR st =
      checkCertTreeTopDown11 t expS expM expR st
  | .leaf s M r reason, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [checkTerminalStageStatePair11LiftFast_eq]
  | .step1 s M r c, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' => simp only [checkCertTreeTopDown11Fast_eq c (s + 1) M r st']
  | .split2 s M r c0 c1, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' =>
          simp only [withNat_eq,
            checkCertTreeTopDown11Fast_eq c0 (s + 1) (2 * M) r st',
            checkCertTreeTopDown11Fast_eq c1 (s + 1) (2 * M) (r + M) st']
  | .split4 s M r c0 c1 c2 c3, expS, expM, expR, st => by
      dsimp only [checkCertTreeTopDown11Fast, checkCertTreeTopDown11]
      rw [advanceStageStatePair11LiftFast_eq]
      cases advanceStageStatePair11Lift s M r st with
      | none => rfl
      | some st' =>
          simp only [withNat_eq,
            checkCertTreeTopDown11Fast_eq c0 (s + 1) (4 * M) r st',
            checkCertTreeTopDown11Fast_eq c1 (s + 1) (4 * M) (r + M) st',
            checkCertTreeTopDown11Fast_eq c2 (s + 1) (4 * M) (r + 2 * M) st',
            checkCertTreeTopDown11Fast_eq c3 (s + 1) (4 * M) (r + 3 * M) st']

theorem checkRootTreeTopDown11Fast_sound (b3 b4 b5 : Bool) (t : CertTree) (root : Nat)
    (hOk : checkCertTreeTopDown11Fast t 0 64 root (initD11FullFast b3 b4 b5) = true) :
    ∀ q : Nat, ¬ Delta11SliceSurvivesBranch b3 b4 b5 (root + q * 64) := by
  intro q ⟨a, hSurv, hb3, hb4, hb5⟩
  rw [checkCertTreeTopDown11Fast_eq, initD11FullFast_eq] at hOk
  have hInit : ValidStageState11 (relCarrier a (root + q * 64)) 0 (initD11Full b3 b4 b5) := by
    rw [← hb3, ← hb4, ← hb5]
    exact initD11Full_valid hSurv
  exact checkCertTreeTopDown11_sound a t 0 64 root (initD11Full b3 b4 b5) hOk q ⟨hSurv, hInit⟩

{gen_topdown11_mod64_forest_block()}

set_option maxRecDepth 200000
set_option maxHeartbeats 0

{br_joined}

theorem delta11_slice_complete_exclusion :
    ∀ n : Nat, ¬ Delta11SliceSurvives n := by
  intro n ⟨a, hSurv⟩
  cases hb3 : relCarrier a n 3 <;> cases hb4 : relCarrier a n 4 <;> cases hb5 : relCarrier a n 5
  · exact delta11_branch_FFF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_FFT_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_FTF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · have hGM := hSurv.relCarrier_gm45
    rw [hb4, hb5] at hGM
    contradiction
  · exact delta11_branch_TFF_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · exact delta11_branch_TFT_complete_exclusion n ⟨a, hSurv, hb3, hb4, hb5⟩
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction
  · have hGM := hSurv.relCarrier_gm34
    rw [hb3, hb4] at hGM
    contradiction

theorem delta11_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta11CandidateSurvivesFor a n :=
  fun hSurv => delta11_slice_complete_exclusion n ⟨a, hSurv⟩

#print axioms ValidPeriodicCol.eval_at_progression11
#print axioms reusable_slice_certificate_topdown11_sound_mod64
#print axioms initD11Full_valid
#print axioms checkCertTreeTopDown11_sound
#print axioms checkRootTreeTopDown11Fast_sound
#print axioms delta11_forestFFF_sem_valid
#print axioms delta11_forestFFT_sem_valid
#print axioms delta11_forestFTF_sem_valid
#print axioms delta11_forestTFF_sem_valid
#print axioms delta11_forestTFT_sem_valid
#print axioms delta11_slice_complete_exclusion
#print axioms delta11_branch_a_complete_exclusion

end WolframRule30CertificateSoundness
"""
    return header + "\n" + shared_core + "\n" + sec11


def main():
    shared = extract_shared_core()
    for d, fn in [
        (9, build_delta9_file),
        (10, build_delta10_file),
        (11, build_delta11_file),
    ]:
        out_path = HERE / f"Rule30Delta{d}SliceCertificateChecker.lean"
        content = fn(shared)
        out_path.write_text(content, encoding="utf-8")
        print(f"Wrote {out_path} ({len(content.splitlines())} lines)")


if __name__ == "__main__":
    main()
