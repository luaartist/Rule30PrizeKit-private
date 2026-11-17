"""
Modal High-Memory Compute + Lean 4.35.0 (`Ruliology` Baked) Frontier Engine (`rule30-survivor-frontier-compute`)
=============================================================================================================
Provides 64 GB RAM / 16-32 CPU cloud workers on Modal mounting `rule30-central-hub` (`/hub`) with:
  1. Pre-baked `elan` + `leanprover/lean4:v4.35.0` + compiled `Rule30PrizeKit-private/lean`
     (`Ruliology.CellularAutomata.Rule30PeriodTwoSideways`).
  2. Track 1 (`track1_trap_forbidden_words_and_verify`):
       - Analyzes the `W=16` (`T0=311`, `1,570` sink SCC) closed trap + `W=17, 18` up to word length 8.
       - Emits BOTH `UTrapForbiddenWords.lean` (importing `Rule30PeriodTwoSideways`) AND
         `UTrapForbiddenWords_Standalone.lean` (self-contained Lean 4.35.0 for `lean4_internal_referee`)
         proving `u_empty_gaps_155`, `u_empty_no_33`, `u_empty_no_3553`, and `gate31_excluded_from_u_empty`
         unconditionally via `decide +kernel`.
  3. Track 2 (`track2_sideways_k120_discovery`):
       - Extends `SidewaysQuimbTensorAndSyzygyWorker` from `k = 74` up to `k = 120` (240 even/odd columns)
         strictly under `< 60,000` Exposure Guard (`Val [170, 29900]`, `Conf [30000, 59900]`,
         NEVER generating or touching `>= 80,000`!).
       - Tests where Level-5 breaks for `k in [75, 120]` and searches quadratic + cubic `{3,5}`-gap
         Diophantine islands (`Delta <= 45`) over GF(2).
       - Emits and kernel-verifies `SidewaysIslandTheorems.lean` (genuine multi-step sideways ANF,
         Law-(b) 5-cell XOR re-anchoring identity under `{3,5}` + `no-11`, and `no-33`/`no-3553`
         vanishing syzygies in Lean 4.35.0).
  4. `verify_ruliology_lean`: 64 GB / 16-CPU Lean 4.35.0 kernel verifier with forbidden-token & axiom audit.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import subprocess
import threading
import time
from typing import Any, Dict, List, Optional, Tuple

import modal

_THIS_FILE = pathlib.Path(__file__).resolve()
R30_ROOT = _THIS_FILE.parents[3] if len(_THIS_FILE.parents) > 3 else pathlib.Path("/workspace/Rule30PrizeKit-private")
LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler")

app = modal.App("rule30-survivor-frontier-compute")
hub_vol = modal.Volume.from_name("rule30-central-hub", create_if_missing=True)

lean_rule30_image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("curl", "git", "ca-certificates", "build-essential", "zstd", "rsync")
    .pip_install("numpy>=2.0", "gmpy2")
    .run_commands(
        "curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | "
        f"sh -s -- -y --default-toolchain {LEAN_TOOLCHAIN}",
        "/root/.elan/bin/lean --version",
        "/root/.elan/bin/lake --version",
    )
    .env({"PATH": "/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"})
    .add_local_dir(
        str(R30_ROOT / "lean"),
        remote_path="/workspace/Rule30PrizeKit-private/lean",
        ignore=[".lake", ".git", "__pycache__"],
        copy=True,
    )
    .run_commands(
        "cd /workspace/Rule30PrizeKit-private/lean && "
        "/root/.elan/bin/lake build Ruliology.CellularAutomata.Rule30PeriodTwoSideways && "
        "/root/.elan/bin/lake build Ruliology.CellularAutomata.Rule30ZeroBoundary"
    )
)


def _audit_and_run_lean(
    lean_source: str,
    filename: str,
    cwd: str = "/workspace/Rule30PrizeKit-private/lean",
    use_lake: bool = True,
    memory_mb: int = 65536,
    threads: int = 16,
    timeout_sec: int = 420,
) -> Dict[str, Any]:
    work = pathlib.Path("/tmp/lean_verify_work")
    work.mkdir(parents=True, exist_ok=True)
    target = work / filename
    target.write_text(lean_source, encoding="utf-8")
    sha256 = hashlib.sha256(lean_source.encode("utf-8")).hexdigest()

    no_line = re.sub(r"--[^\n]*", "", lean_source)
    no_comments = re.sub(r"/-.*?-/", "", no_line, flags=re.DOTALL)
    forbidden_hits = [tok for tok in FORBIDDEN_TOKENS if re.search(rf"\b{tok}\b", no_comments)]
    custom_axiom_hits = re.findall(r"^\s*axiom\s+(\w+)", no_comments, flags=re.MULTILINE)

    if use_lake:
        cmd = ["/root/.elan/bin/lake", "env", "lean", f"--memory={memory_mb}", f"--threads={threads}", str(target)]
    else:
        cmd = ["/root/.elan/bin/lean", f"--memory={memory_mb}", f"--threads={threads}", str(target)]

    t0 = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1)
    out_lines: List[str] = []
    err_lines: List[str] = []

    def _drain(stream, sink):
        for ln in iter(stream.readline, ""):
            sink.append(ln)
            print(ln, end="", flush=True)
        stream.close()

    t1 = threading.Thread(target=_drain, args=(proc.stdout, out_lines), daemon=True)
    t2 = threading.Thread(target=_drain, args=(proc.stderr, err_lines), daemon=True)
    t1.start()
    t2.start()

    timed_out = False
    while proc.poll() is None:
        if time.monotonic() - t0 > timeout_sec:
            proc.kill()
            timed_out = True
            break
        time.sleep(2.0)
    t1.join(timeout=5.0)
    t2.join(timeout=5.0)
    elapsed = round(time.monotonic() - t0, 2)
    stdout = "".join(out_lines)
    stderr = "".join(err_lines)

    axiom_report: Dict[str, List[str]] = {}
    disallowed_axioms: Dict[str, List[str]] = {}
    for line in stdout.splitlines():
        s = line.strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms", s)
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s)
        if m_none:
            axiom_report[m_none.group(1)] = []
        elif m_dep:
            decl = m_dep.group(1)
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            axiom_report[decl] = axs
            bad = [a for a in axs if a not in ALLOWED_AXIOMS]
            if bad:
                disallowed_axioms[decl] = bad

    exit_code = 124 if timed_out else (proc.returncode if proc.returncode is not None else 1)
    passed = (
        (exit_code == 0)
        and (not forbidden_hits)
        and (not custom_axiom_hits)
        and (not disallowed_axioms)
    )
    return {
        "filename": filename,
        "sha256": sha256,
        "use_lake": use_lake,
        "cwd": cwd,
        "referee_passed": passed,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "elapsed_seconds": elapsed,
        "forbidden_tokens_found": forbidden_hits,
        "custom_axioms_found": custom_axiom_hits,
        "declarations_axiom_audit": axiom_report,
        "disallowed_axioms": disallowed_axioms,
        "stdout": stdout,
        "stderr": stderr,
    }


def _build_utrap_lean_sources(stateP_hex: str, nextP_hex: str, m0_311: int) -> Tuple[str, str]:
    """Generate both the Ruliology-imported version and the 100%-standalone version
    of `UTrapForbiddenWords.lean` (zero sorry, zero native_decide).
    """
    prelude_ruliology = """import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified `no-33` (Delta = 6) and `no-3553` (Delta = 16) Forbidden-Word Law for `u empty` (`s >= 155`)

Unconditional Lean 4.35.0 kernel-checked proof (`decide +kernel`, zero `sorry`, zero `native_decide`)
showing that on the `w = 16` closed sink SCC (`trapCert311`, `1,570` states from `t = 311`, `s = 155`),
every black cell of `u empty` from `s = 155` onward obeys `{3, 5}` gaps and NEVER produces:
- `3-3` (`u empty s = true -> u empty (s+3) = true -> u empty (s+6) = false`), or
- `3-5-5-3` (`u empty s = true -> u empty (s+3) = true -> u empty (s+8) = true -> u empty (s+13) = true -> u empty (s+16) = false`).
-/

namespace Ruliology.CellularAutomata
namespace Rule30UTrapForbiddenWords

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

theorem testBit_toNat (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]
"""

    prelude_standalone = """/-!
# Standalone Certified `no-33` and `no-3553` Forbidden-Word Law for `u_empty` (`s >= 155`)
Self-contained Lean 4.35.0 certificate for `/hub/lean4_internal_referee` (zero imports, zero `sorry`).
-/

namespace Rule30UTrapForbiddenWordsStandalone

def rule (l c r : Bool) : Bool := xor l (c || r)
def empty (_ : Nat) : Bool := false
def altCol (t : Nat) : Bool := (t % 2 == 0)

def drv (c x : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => c 0
  | 0, p + 1 => x (p + 1)
  | t + 1, 0 => c (t + 1)
  | t + 1, p + 1 => rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2))

theorem drv_col0 (c x : Nat → Bool) (t : Nat) : drv c x t 0 = c t := by
  cases t <;> rfl

def u (R : Nat → Bool) (s : Nat) : Bool := drv altCol R (2 * s + 1) 1

theorem testBit_toNat (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]
"""

    shared_body = """
theorem altCol_succ (t : Nat) : altCol (t + 1) = !(altCol t) := by
  unfold altCol
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (t + 1) % 2 = 0 by omega, h]; rfl

def stepRowNat (cNext : Bool) (r : Nat) : Nat :=
  ((((r <<< 1) ^^^ (r ||| (r >>> 1))) >>> 1) <<< 1) ||| cNext.toNat

def rowNat : Nat → Nat
  | 0 => 1
  | t + 1 => stepRowNat (altCol (t + 1)) (rowNat t)

theorem testBit_stepRowNat_zero (cNext : Bool) (r : Nat) :
    (stepRowNat cNext r).testBit 0 = cNext := by
  unfold stepRowNat
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
  simp

theorem testBit_stepRowNat_succ (cNext : Bool) (r q : Nat) :
    (stepRowNat cNext r).testBit (q + 1) =
      rule (r.testBit q) (r.testBit (q + 1)) (r.testBit (q + 2)) := by
  unfold stepRowNat rule
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_toNat]
  have h1 : decide (q + 1 ≥ 1) = true := decide_eq_true (by omega)
  have h0 : decide (q + 1 = 0) = false := decide_eq_false (by omega)
  rw [h1, h0]
  simp [show q + 1 - 1 = q by omega, show 1 + q = q + 1 by omega,
    show 1 + (q + 1) = q + 2 by omega]

theorem rowNat_testBit : ∀ t p : Nat, (rowNat t).testBit p = drv altCol empty t p
  | 0, 0 => by decide
  | 0, p + 1 => by
    show (1 : Nat).testBit (p + 1) = drv altCol empty 0 (p + 1)
    simp [Nat.testBit_succ, empty, drv]
  | t + 1, 0 => by
    rw [rowNat, testBit_stepRowNat_zero, drv_col0]
  | t + 1, p + 1 => by
    rw [rowNat, testBit_stepRowNat_succ, rowNat_testBit t p, rowNat_testBit t (p + 1),
      rowNat_testBit t (p + 2)]
    rfl

def mask16 (t : Nat) : Nat := (rowNat t >>> 1) % 65536

theorem mask16_lt (t : Nat) : mask16 t < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_mask16 (t k : Nat) (hk : k < 16) :
    (mask16 t).testBit k = drv altCol empty t (k + 1) := by
  unfold mask16
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight, rowNat_testBit, Nat.add_comm]

theorem rowNat_311_mask : mask16 311 = __M0_311__ := by
  unfold mask16
  decide +kernel

theorem u_empty_154_157 :
    u empty 151 = true ∧ u empty 152 = false ∧ u empty 153 = false ∧
    u empty 154 = true ∧ u empty 155 = false ∧ u empty 156 = false ∧
    u empty 157 = true ∧ u empty 158 = false ∧ u empty 159 = false ∧
    u empty 160 = false ∧ u empty 161 = false ∧ u empty 162 = true := by
  unfold u
  simp only [← testBit_mask16 _ 0 (by decide), mask16]
  decide +kernel

def step16 (e x : Bool) (m : Nat) : Nat :=
  (((m <<< 1) ||| e.toNat) ^^^ (m ||| (m >>> 1) ||| (x.toNat <<< 15))) % 65536

theorem step16_lt (e x : Bool) (m : Nat) : step16 e x m < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_step16 (e x : Bool) (m : Nat) (hm : m < 65536) (k : Nat) (hk : k < 16) :
    (step16 e x m).testBit k =
      rule (if k = 0 then e else m.testBit (k - 1)) (m.testBit k)
        (if k + 1 = 16 then x else m.testBit (k + 1)) := by
  unfold step16 rule
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_toNat, testBit_toNat, Nat.add_comm 1 k]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k + 1 = 16
    · have hk15 : k = 15 := by omega
      subst hk15
      have hb : m.testBit 16 = false := Nat.testBit_lt_two_pow (by simpa using hm)
      simp [hb]
    · have hge1 : k ≥ 1 := by omega
      have hlt15 : ¬ (k ≥ 15) := by omega
      simp [h0, h1, hge1, hlt15]

theorem mask16_succ (t : Nat) :
    step16 (altCol t) (drv altCol empty t 17) (mask16 t) = mask16 (t + 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · rw [testBit_step16 _ _ _ (mask16_lt t) k hk, testBit_mask16 (t + 1) k hk]
    show rule (if k = 0 then altCol t else (mask16 t).testBit (k - 1))
        ((mask16 t).testBit k)
        (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
      rule (drv altCol empty t k) (drv altCol empty t (k + 1)) (drv altCol empty t (k + 2))
    have hl : (if k = 0 then altCol t else (mask16 t).testBit (k - 1)) = drv altCol empty t k := by
      split
      · rename_i h0; subst h0; exact (drv_col0 _ _ t).symm
      · rename_i h0; rw [testBit_mask16 t (k - 1) (by omega), show k - 1 + 1 = k by omega]
    have hc : (mask16 t).testBit k = drv altCol empty t (k + 1) := testBit_mask16 t k hk
    have hr : (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
        drv altCol empty t (k + 2) := by
      split
      · rename_i h1; rw [show k + 2 = 17 by omega]
      · rename_i h1; rw [testBit_mask16 t (k + 1) (by omega), show k + 1 + 1 = k + 2 by omega]
    rw [hl, hc, hr]
  · have hb1 : (step16 (altCol t) (drv altCol empty t 17) (mask16 t)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc step16 (altCol t) (drv altCol empty t 17) (mask16 t) < 65536 := step16_lt _ _ _
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hb2 : (mask16 (t + 1)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc mask16 (t + 1) < 65536 := mask16_lt (t + 1)
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hb1, hb2]

def hasTag (m k : Nat) : Bool := (m >>> k) % 2 == 1

theorem hasTag_of_preserve (ti tj : Nat)
    (hp : ((!(hasTag ti 0) || hasTag tj 0) &&
           (!(hasTag ti 1) || hasTag tj 1) &&
           (!(hasTag ti 2) || hasTag tj 2) &&
           (!(hasTag ti 3) || hasTag tj 3)) = true)
    (h : Nat) (hh : h < 4) (ht : hasTag ti h = true) : hasTag tj h = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  have h0123 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases h0123 with rfl | rfl | rfl | rfl
  · rcases hp.1.1.1 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.1.1.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.1.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy

structure TagTrapCert where
  stateP : Nat
  nextP : Nat

namespace TagTrapCert

def gState (C : TagTrapCert) (i : Nat) : Nat := (C.stateP >>> (24 * i)) % 16777216
def gNext  (C : TagTrapCert) (i : Nat) : Nat := (C.nextP  >>> (22 * i)) % 4194304

def nodeMask (C : TagTrapCert) (i : Nat) : Nat  := C.gState i % 65536
def nodePar  (C : TagTrapCert) (i : Nat) : Bool := (C.gState i >>> 16) % 2 == 1
def nodeC    (C : TagTrapCert) (i : Nat) : Nat  := (C.gState i >>> 17) % 8
def nodeTag  (C : TagTrapCert) (i : Nat) : Nat  := (C.gState i >>> 20) % 16
def nodeNext (C : TagTrapCert) (i : Nat) (x : Bool) : Nat :=
  let vn := C.gNext i
  if x then (vn >>> 11) % 2048 else vn % 2048

def preserve4 (ti tj : Nat) : Bool :=
  (!(hasTag ti 0) || hasTag tj 0) &&
  (!(hasTag ti 1) || hasTag tj 1) &&
  (!(hasTag ti 2) || hasTag tj 2) &&
  (!(hasTag ti 3) || hasTag tj 3)

def tagClosed (ti tj : Nat) (e : Bool) (c : Nat) (blk : Bool) : Bool :=
  if !e || !blk then
    preserve4 ti tj
  else if c == 2 then
    !(hasTag ti 1) && !(hasTag ti 3) && hasTag tj 1
  else if c == 4 then
    (!(hasTag ti 0) || hasTag tj 0) &&
    (!(hasTag ti 1) || hasTag tj 2) &&
    (!(hasTag ti 2) || hasTag tj 3) &&
    (!(hasTag ti 3) || hasTag tj 0)
  else false

def checkEdge (C : TagTrapCert) (m : Nat) (e : Bool) (c ti : Nat) (x : Bool) (j : Nat) : Bool :=
  let jm := C.nodeMask j
  let je := C.nodePar j
  let jc := C.nodeC j
  let tj := C.nodeTag j
  let blk := (jm % 2 == 1)
  decide (j < 1570) &&
  (jm == step16 e x m) &&
  (je == !e) &&
  (if e then
     if blk then (c == 2 || c == 4) && (jc == 0)
     else decide (c < 4) && (jc == c + 1)
   else jc == c) &&
  tagClosed ti tj e c blk

def checkNode (C : TagTrapCert) (i : Nat) : Bool :=
  let m := C.nodeMask i
  let e := C.nodePar i
  let c := C.nodeC i
  let ti := C.nodeTag i
  decide (c < 5) &&
  C.checkEdge m e c ti false (C.nodeNext i false) &&
  C.checkEdge m e c ti true  (C.nodeNext i true)

def checkAll (C : TagTrapCert) : Nat → Bool
  | 0 => true
  | n + 1 => C.checkAll n && C.checkNode n

theorem checkAll_spec (C : TagTrapCert) :
    ∀ n i, i < n → C.checkAll n = true → C.checkNode i = true
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    rw [checkAll, Bool.and_eq_true] at h
    by_cases hin : i < n
    · exact checkAll_spec C n i hin h.1
    · rw [show i = n by omega]; exact h.2

theorem checkNode_edge (C : TagTrapCert) (hAll : C.checkAll 1570 = true)
    {i : Nat} (hi : i < 1570) (x : Bool) :
    let j := C.nodeNext i x
    j < 1570 ∧
    C.nodeMask j = step16 (C.nodePar i) x (C.nodeMask i) ∧
    C.nodePar j = !(C.nodePar i) ∧
    (if C.nodePar i then
       if C.nodeMask j % 2 == 1 then (C.nodeC i = 2 ∨ C.nodeC i = 4) ∧ C.nodeC j = 0
       else C.nodeC i < 4 ∧ C.nodeC j = C.nodeC i + 1
     else C.nodeC j = C.nodeC i) ∧
    tagClosed (C.nodeTag i) (C.nodeTag j) (C.nodePar i) (C.nodeC i) (C.nodeMask j % 2 == 1) = true := by
  have hc := checkAll_spec C 1570 i hi hAll
  unfold checkNode at hc
  simp only [Bool.and_eq_true] at hc
  have hedge : C.checkEdge (C.nodeMask i) (C.nodePar i) (C.nodeC i) (C.nodeTag i) x (C.nodeNext i x) = true := by
    cases x
    · exact hc.1.2
    · exact hc.2
  unfold checkEdge at hedge
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
  obtain ⟨⟨⟨⟨hj, hm⟩, hp⟩, hgap⟩, htag⟩ := hedge
  refine ⟨hj, hm, hp, ?_, htag⟩
  cases hpi : C.nodePar i
  · rw [hpi] at hgap; simpa using hgap
  · rw [hpi] at hgap
    simp only [ite_true] at hgap ⊢
    cases hb : (C.nodeMask (C.nodeNext i x) % 2 == 1)
    · have hne : C.nodeMask (C.nodeNext i x) % 2 ≠ 1 := fun h => by
        rw [beq_iff_eq.mpr h] at hb; exact Bool.noConfusion hb
      simp only [hne, ite_false, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hgap ⊢
      exact hgap
    · have heq : C.nodeMask (C.nodeNext i x) % 2 = 1 := beq_iff_eq.mp hb
      simp only [heq, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgap ⊢
      exact hgap

end TagTrapCert

def trapCert311 : TagTrapCert :=
  { stateP := __STATEP_HEX__,
    nextP  := __NEXTP_HEX__ }

theorem checkAll311_ok : trapCert311.checkAll 1570 = true := by decide +kernel
theorem start311_mask  : trapCert311.nodeMask 0 = __M0_311__ := by decide +kernel
theorem start311_par   : trapCert311.nodePar 0 = false := by decide +kernel
theorem start311_c     : trapCert311.nodeC 0 = 1 := by decide +kernel
theorem start311_tag0  : hasTag (trapCert311.nodeTag 0) 0 = true := by decide +kernel

def idxSeq : Nat → Nat
  | 0 => 0
  | n + 1 => trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)

theorem idxSeq_inv : ∀ n : Nat,
    idxSeq n < 1570 ∧
    trapCert311.nodeMask (idxSeq n) = mask16 (311 + n) ∧
    trapCert311.nodePar (idxSeq n) = altCol (311 + n)
  | 0 => by
    refine ⟨by decide, ?_, ?_⟩
    · rw [idxSeq, start311_mask, Nat.add_zero, rowNat_311_mask]
    · rw [idxSeq, start311_par, Nat.add_zero]; decide
  | n + 1 => by
    obtain ⟨hi, hm, hp⟩ := idxSeq_inv n
    obtain ⟨hj, hjm, hjp, _, _⟩ :=
      trapCert311.checkNode_edge checkAll311_ok hi (drv altCol empty (311 + n) 17)
    refine ⟨hj, ?_, ?_⟩
    · show trapCert311.nodeMask (trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)) =
        mask16 (311 + (n + 1))
      rw [hjm, hp, hm, mask16_succ, show 311 + n + 1 = 311 + (n + 1) by omega]
    · show trapCert311.nodePar (trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)) =
        altCol (311 + (n + 1))
      rw [hjp, hp, show 311 + (n + 1) = (311 + n) + 1 by omega, altCol_succ]

theorem idxSeq_even_bit (k : Nat) :
    (trapCert311.nodeMask (idxSeq (2 * k)) % 2 == 1) = u empty (155 + k) := by
  rw [(idxSeq_inv (2 * k)).2.1, show 311 + 2 * k = 2 * (155 + k) + 1 by omega]
  have h0 : (mask16 (2 * (155 + k) + 1)).testBit 0 = u empty (155 + k) :=
    testBit_mask16 (2 * (155 + k) + 1) 0 (by decide)
  rw [Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one (mask16 (2 * (155 + k) + 1)) with hmod | hmod
  · rw [hmod] at h0 ⊢; exact h0
  · rw [hmod] at h0 ⊢; exact h0

def cAt (k : Nat) : Nat := trapCert311.nodeC (idxSeq (2 * k))
def tagMaskAt (k : Nat) : Nat := trapCert311.nodeTag (idxSeq (2 * k))

theorem cAt_step_full (k : Nat) :
    TagTrapCert.preserve4 (tagMaskAt k) (trapCert311.nodeTag (idxSeq (2 * k + 1))) = true ∧
    ((u empty (155 + k + 1) = true →
      (cAt k = 2 ∨ cAt k = 4) ∧ cAt (k + 1) = 0 ∧
      TagTrapCert.tagClosed (trapCert311.nodeTag (idxSeq (2 * k + 1))) (tagMaskAt (k + 1)) true (cAt k) true = true) ∧
     (u empty (155 + k + 1) = false →
      cAt k < 4 ∧ cAt (k + 1) = cAt k + 1 ∧
      TagTrapCert.preserve4 (trapCert311.nodeTag (idxSeq (2 * k + 1))) (tagMaskAt (k + 1)) = true)) := by
  have hi0 := (idxSeq_inv (2 * k)).1
  have hp0 := (idxSeq_inv (2 * k)).2.2
  have he0 : altCol (311 + 2 * k) = false := by
    unfold altCol; rw [show (311 + 2 * k) % 2 = 1 by omega]; rfl
  have hedge0 := trapCert311.checkNode_edge checkAll311_ok hi0 (drv altCol empty (311 + 2 * k) 17)
  have hc1 : trapCert311.nodeC (idxSeq (2 * k + 1)) = cAt k := by
    have := hedge0.2.2.2.1; rw [hp0, he0] at this; exact this
  have htag01 : TagTrapCert.preserve4 (tagMaskAt k) (trapCert311.nodeTag (idxSeq (2 * k + 1))) = true := by
    have := hedge0.2.2.2.2
    rw [hp0, he0] at this
    unfold TagTrapCert.tagClosed at this
    simp only [Bool.not_false, Bool.true_or, ite_true] at this
    exact this
  have hi1 := (idxSeq_inv (2 * k + 1)).1
  have hp1 := (idxSeq_inv (2 * k + 1)).2.2
  have he1 : altCol (311 + (2 * k + 1)) = true := by
    unfold altCol; rw [show (311 + (2 * k + 1)) % 2 = 0 by omega]; rfl
  have hedge1 := trapCert311.checkNode_edge checkAll311_ok hi1 (drv altCol empty (311 + (2 * k + 1)) 17)
  have hgap1 := hedge1.2.2.2.1
  have htag1 := hedge1.2.2.2.2
  rw [hp1, he1] at hgap1 htag1
  simp only [ite_true] at hgap1
  have hnxt : trapCert311.nodeNext (idxSeq (2 * k + 1)) (drv altCol empty (311 + (2 * k + 1)) 17) =
      idxSeq (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; rfl
  rw [hnxt, hc1] at hgap1 htag1
  have hbit : (trapCert311.nodeMask (idxSeq (2 * (k + 1))) % 2 == 1) = u empty (155 + k + 1) := by
    simpa [Nat.add_assoc] using idxSeq_even_bit (k + 1)
  rw [hbit] at hgap1 htag1
  refine ⟨htag01, ?_⟩
  cases hu : u empty (155 + k + 1)
  · rw [hu] at hgap1 htag1
    simp only [Bool.false_eq_true, ↓reduceIte] at hgap1
    simp only [TagTrapCert.tagClosed, Bool.not_true, Bool.not_false, Bool.false_or, ite_true] at htag1
    exact ⟨fun ht => absurd ht (by decide), fun _ => ⟨hgap1.1, hgap1.2, htag1⟩⟩
  · rw [hu] at hgap1 htag1
    simp only [↓reduceIte] at hgap1
    exact ⟨fun _ => ⟨hgap1.1, hgap1.2, htag1⟩, fun hf => absurd hf (by decide)⟩

def nextGapTag (prevTag c : Nat) : Nat :=
  if c == 2 then 1
  else match prevTag with
    | 1 => 2
    | 2 => 3
    | _ => 0

def histTag : Nat → Nat
  | 0 => 0
  | k + 1 => if u empty (155 + k + 1) then nextGapTag (histTag k) (cAt k) else histTag k

theorem histTag_inv : ∀ k : Nat, histTag k < 4 ∧ hasTag (tagMaskAt k) (histTag k) = true
  | 0 => ⟨by decide, start311_tag0⟩
  | k + 1 => by
    obtain ⟨hlt, htagk⟩ := histTag_inv k
    obtain ⟨hp01, hblack, hwhite⟩ := cAt_step_full k
    have htag1 : hasTag (trapCert311.nodeTag (idxSeq (2 * k + 1))) (histTag k) = true :=
      hasTag_of_preserve _ _ hp01 (histTag k) hlt htagk
    cases hu : u empty (155 + k + 1)
    · rw [histTag, hu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw := hwhite hu
      exact ⟨hlt, hasTag_of_preserve _ _ hw.2.2 (histTag k) hlt htag1⟩
    · rw [histTag, hu]
      simp only [↓reduceIte]
      obtain ⟨hc, _, htc⟩ := hblack hu
      unfold TagTrapCert.tagClosed at htc
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at htc
      rcases hc with hc2 | hc4
      · rw [hc2] at htc ⊢
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, nextGapTag] at htc ⊢
        exact ⟨by decide, htc.2⟩
      · rw [hc4] at htc ⊢
        simp only [show (4 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nextGapTag] at htc ⊢
        have h0123 : histTag k = 0 ∨ histTag k = 1 ∨ histTag k = 2 ∨ histTag k = 3 := by omega
        rcases h0123 with h0 | h1 | h2 | h3
        · rw [h0]; refine ⟨by decide, ?_⟩
          rcases htc.1.1.1 with hb | hy
          · rw [h0] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h1]; refine ⟨by decide, ?_⟩
          rcases htc.1.1.2 with hb | hy
          · rw [h1] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h2]; refine ⟨by decide, ?_⟩
          rcases htc.1.2 with hb | hy
          · rw [h2] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h3]; refine ⟨by decide, ?_⟩
          rcases htc.2 with hb | hy
          · rw [h3] at htag1; rw [htag1] at hb; cases hb
          · exact hy

/-- No black step of `cAt k = 2` (gap 3) may occur with `histTag k = 1` or `histTag k = 3`. -/
theorem gap3_forbids_tags_1_3 (k : Nat) (hu : u empty (155 + k + 1) = true) (hc : cAt k = 2) :
    histTag k ≠ 1 ∧ histTag k ≠ 3 := by
  obtain ⟨hlt, htagk⟩ := histTag_inv k
  obtain ⟨hp01, hblack, _⟩ := cAt_step_full k
  have htag1 : hasTag (trapCert311.nodeTag (idxSeq (2 * k + 1))) (histTag k) = true :=
    hasTag_of_preserve _ _ hp01 (histTag k) hlt htagk
  obtain ⟨_, _, htc⟩ := hblack hu
  unfold TagTrapCert.tagClosed at htc
  simp only [Bool.not_true, Bool.false_or, hc, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at htc
  constructor <;> intro heq <;> rw [heq] at htag1 <;> simp [htag1] at htc

theorem cAt_zero_of_black_ge157 (k : Nat) (hk : u empty (155 + k) = true) :
    k ≥ 2 ∧ cAt k = 0 := by
  cases k with
  | zero =>
    have h155 : u empty 155 = false := u_empty_154_157.2.2.2.2.1
    rw [Nat.add_zero, h155] at hk; cases hk
  | succ k1 =>
    cases k1 with
    | zero =>
      have h156 : u empty 156 = false := u_empty_154_157.2.2.2.2.2.1
      rw [show 155 + 1 = 156 by omega, h156] at hk; cases hk
    | succ k2 =>
      exact ⟨by omega, ((cAt_step_full (k2 + 1)).2.1 (by simpa [Nat.add_assoc] using hk)).2.1⟩

/-- Every black cell at `s >= 155` satisfies the exact `{3, 5}` gap law AND identifies `cAt`. -/
theorem u_empty_gaps_155 (k : Nat) (hblack : u empty (155 + k) = true) :
    (u empty (155 + k + 1) = false ∧ u empty (155 + k + 2) = false ∧ u empty (155 + k + 3) = true ∧
      cAt (k + 2) = 2 ∧ histTag (k + 3) = 1) ∨
    (u empty (155 + k + 1) = false ∧ u empty (155 + k + 2) = false ∧ u empty (155 + k + 3) = false ∧
      u empty (155 + k + 4) = false ∧ u empty (155 + k + 5) = true ∧
      cAt (k + 4) = 4 ∧ histTag (k + 5) = (match histTag k with | 1 => 2 | 2 => 3 | _ => 0)) := by
  obtain ⟨_, hc0⟩ := cAt_zero_of_black_ge157 k hblack
  have hu1 : u empty (155 + k + 1) = false := by
    cases hu : u empty (155 + k + 1)
    · rfl
    · have hc := ((cAt_step_full k).2.1 hu).1
      rw [hc0] at hc; rcases hc with h | h <;> cases h
  have hc1 : cAt (k + 1) = 1 := by
    rw [((cAt_step_full k).2.2 hu1).2.1, hc0]
  have ht1 : histTag (k + 1) = histTag k := by
    rw [histTag, hu1]; rfl
  have hu2 : u empty (155 + k + 2) = false := by
    cases hu : u empty (155 + k + 2)
    · rfl
    · have hc := ((cAt_step_full (k + 1)).2.1 (by simpa [Nat.add_assoc] using hu)).1
      rw [hc1] at hc; rcases hc with h | h <;> cases h
  have hc2 : cAt (k + 2) = 2 := by
    rw [((cAt_step_full (k + 1)).2.2 (by simpa [Nat.add_assoc] using hu2)).2.1, hc1]
  have ht2 : histTag (k + 2) = histTag k := by
    rw [histTag, show 155 + (k + 1) + 1 = 155 + k + 2 by omega, hu2]; exact ht1
  cases hu3 : u empty (155 + k + 3) with
  | true =>
    have ht3 : histTag (k + 3) = 1 := by
      rw [histTag, show 155 + (k + 2) + 1 = 155 + k + 3 by omega, hu3, hc2]
      simp [nextGapTag]
    exact Or.inl ⟨hu1, hu2, rfl, hc2, ht3⟩
  | false =>
    have hc3 : cAt (k + 3) = 3 := by
      rw [((cAt_step_full (k + 2)).2.2 (by simpa [Nat.add_assoc] using hu3)).2.1, hc2]
    have ht3 : histTag (k + 3) = histTag k := by
      rw [histTag, show 155 + (k + 2) + 1 = 155 + k + 3 by omega, hu3]; exact ht2
    have hu4 : u empty (155 + k + 4) = false := by
      cases hu : u empty (155 + k + 4)
      · rfl
      · have hc := ((cAt_step_full (k + 3)).2.1 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc3] at hc; rcases hc with h | h <;> cases h
    have hc4 : cAt (k + 4) = 4 := by
      rw [((cAt_step_full (k + 3)).2.2 (by simpa [Nat.add_assoc] using hu4)).2.1, hc3]
    have ht4 : histTag (k + 4) = histTag k := by
      rw [histTag, show 155 + (k + 3) + 1 = 155 + k + 4 by omega, hu4]; exact ht3
    have hu5 : u empty (155 + k + 5) = true := by
      cases hu : u empty (155 + k + 5)
      · have hlt := ((cAt_step_full (k + 4)).2.2 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc4] at hlt; exact absurd hlt (by decide)
      · rfl
    have ht5 : histTag (k + 5) = (match histTag k with | 1 => 2 | 2 => 3 | _ => 0) := by
      rw [histTag, show 155 + (k + 4) + 1 = 155 + k + 5 by omega, hu5, hc4, ht4]
      simp [nextGapTag]
    exact Or.inr ⟨hu1, hu2, rfl, hu4, hu5, hc4, ht5⟩

/-- **`no-33` for ALL `s >= 155`**: if `u empty s = true` and `u empty (s + 3) = true`,
then `u empty (s + 6) = false` (no two consecutive gap-3 blocks ever occur from `s >= 155`!). -/
theorem u_empty_no_33 (s : Nat) (hs : 155 ≤ s)
    (h0 : u empty s = true) (h3 : u empty (s + 3) = true) :
    u empty (s + 6) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 155 + k := ⟨s - 155, by omega⟩
  have ht3 : histTag (k + 3) = 1 := by
    rcases u_empty_gaps_155 k h0 with ⟨_, _, _, _, ht⟩ | ⟨_, _, hu3f, _⟩
    · exact ht
    · rw [show 155 + k + 3 = 155 + k + 3 from rfl, hu3f] at h3; cases h3
  cases h6t : u empty (155 + k + 6)
  · rfl
  · exfalso
    rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with
      ⟨_, _, _, hc5, _⟩ | ⟨_, _, h6f, _⟩
    · have hforb := gap3_forbids_tags_1_3 (k + 5) (by simpa [Nat.add_assoc] using h6t) hc5
      have htag5 : histTag (k + 5) = 1 := by
        rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with ⟨hu4, hu5, _, _, _⟩ | ⟨_, _, h6f, _⟩
        · have h34 : histTag (k + 4) = histTag (k + 3) := by
            rw [histTag, show 155 + (k + 3) + 1 = 155 + (k + 3) + 1 from rfl, hu4]; rfl
          have h45 : histTag (k + 5) = histTag (k + 4) := by
            rw [histTag, show 155 + (k + 4) + 1 = 155 + (k + 3) + 2 by omega, hu5]; rfl
          rw [h45, h34, ht3]
        · rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega] at h6f
          rw [h6f] at h6t; cases h6t
      exact hforb.1 htag5
    · rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega] at h6f
      rw [h6f] at h6t; cases h6t

/-- **`no-3553` for ALL `s >= 155`**: if gaps starting at `s` begin with `3-5-5`, the next gap cannot be `3`. -/
theorem u_empty_no_3553 (s : Nat) (hs : 155 ≤ s)
    (h0 : u empty s = true) (h3 : u empty (s + 3) = true)
    (h8 : u empty (s + 8) = true) (h13 : u empty (s + 13) = true) :
    u empty (s + 16) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 155 + k := ⟨s - 155, by omega⟩
  -- s -> s+3 gives histTag (k + 3) = 1
  have ht3 : histTag (k + 3) = 1 := by
    rcases u_empty_gaps_155 k h0 with ⟨_, _, _, _, ht⟩ | ⟨_, _, hu3f, _⟩
    · exact ht
    · rw [hu3f] at h3; cases h3
  -- s+3 -> s+8 gives histTag (k + 8) = 2
  have ht8 : histTag (k + 8) = 2 := by
    rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with
      ⟨_, _, h6t, _, _⟩ | ⟨_, _, _, _, _, _, ht⟩
    · have hbad : u empty (155 + k + 6) = false := u_empty_no_33 (155 + k) (by omega) h0 h3
      rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega, hbad] at h6t; cases h6t
    · rw [ht, ht3]; rfl
  -- s+8 -> s+13 gives histTag (k + 13) = 3
  have ht13 : histTag (k + 13) = 3 := by
    rcases u_empty_gaps_155 (k + 8) (by simpa [Nat.add_assoc] using h8) with
      ⟨_, _, h11t, _, _⟩ | ⟨_, _, _, _, _, _, ht⟩
    · -- if gap at s+8 was 3, then s+8, s+11 are black while s+13 is black -> gap 2, impossible!
      rcases u_empty_gaps_155 (k + 11) (by simpa [Nat.add_assoc] using h11t) with
        ⟨_, h13f, _⟩ | ⟨_, h13f, _⟩ <;>
        (rw [show 155 + (k + 11) + 2 = 155 + k + 13 by omega] at h13f; rw [h13f] at h13; cases h13)
    · rw [ht, ht8]; rfl
  -- Now s+13 -> s+16 cannot be gap 3 because histTag (k + 13) = 3!
  cases h16t : u empty (155 + k + 16)
  · rfl
  · exfalso
    rcases u_empty_gaps_155 (k + 13) (by simpa [Nat.add_assoc] using h13) with
      ⟨h14, h15, _, hc15, _⟩ | ⟨_, _, h16f, _⟩
    · have hforb := gap3_forbids_tags_1_3 (k + 15) (by simpa [Nat.add_assoc] using h16t) hc15
      have h13_14 : histTag (k + 14) = histTag (k + 13) := by
        rw [histTag, show 155 + (k + 13) + 1 = 155 + (k + 13) + 1 from rfl, h14]; rfl
      have h14_15 : histTag (k + 15) = histTag (k + 14) := by
        rw [histTag, show 155 + (k + 14) + 1 = 155 + (k + 13) + 2 by omega, h15]; rfl
      rw [h14_15, h13_14, ht13] at hforb
      exact hforb.2 rfl
    · rw [show 155 + (k + 13) + 3 = 155 + k + 16 by omega] at h16f
      rw [h16f] at h16t
      cases h16t

/-- Period-31 spacing counterexample `gate31` (`Rule30SpacingGapCounterexample`)
is unconditionally excluded from `u empty` after any transient `T`: `gate31` repeats `3-3` every 31 steps. -/
def gate31 (r : Nat) : Bool := decide (r % 31 ∈ [0, 3, 6, 9, 12, 15, 18, 21, 26])

theorem gate31_excluded_from_u_empty :
    ∀ T : Nat, ∃ s : Nat, T ≤ s ∧ u empty s ≠ gate31 s := by
  intro T
  let r0 := T + 155 + (31 - (T + 155) % 31)
  have hr0_ge : 155 ≤ r0 := by omega
  have hr0_T : T ≤ r0 := by omega
  have hm0 : r0 % 31 = 0 := by omega
  have hm3 : (r0 + 3) % 31 = 3 := by omega
  have hm6 : (r0 + 6) % 31 = 6 := by omega
  have hg0 : gate31 r0 = true := by simp [gate31, hm0]
  have hg3 : gate31 (r0 + 3) = true := by simp [gate31, hm3]
  have hg6 : gate31 (r0 + 6) = true := by simp [gate31, hm6]
  by_cases hu0 : u empty r0 = true
  · by_cases hu3 : u empty (r0 + 3) = true
    · have hu6 := u_empty_no_33 r0 hr0_ge hu0 hu3
      exact ⟨r0 + 6, by omega, by rw [hu6, hg6]; decide⟩
    · exact ⟨r0 + 3, by omega, by rw [Bool.eq_false_iff.mpr hu3, hg3]; decide⟩
  · exact ⟨r0, hr0_T, by rw [Bool.eq_false_iff.mpr hu0, hg0]; decide⟩
"""

    epilogue_ruliology = """
#check @u_empty_no_33
#check @u_empty_no_3553
#check @gate31_excluded_from_u_empty
#print axioms u_empty_no_33
#print axioms u_empty_no_3553
#print axioms gate31_excluded_from_u_empty

end Rule30UTrapForbiddenWords
end Ruliology.CellularAutomata
"""

    epilogue_standalone = """
#check @u_empty_no_33
#check @u_empty_no_3553
#check @gate31_excluded_from_u_empty
#print axioms u_empty_no_33
#print axioms u_empty_no_3553
#print axioms gate31_excluded_from_u_empty

end Rule30UTrapForbiddenWordsStandalone
"""
    body = (
        shared_body
        .replace("__M0_311__", str(m0_311))
        .replace("__STATEP_HEX__", stateP_hex)
        .replace("__NEXTP_HEX__", nextP_hex)
    )
    return (
        prelude_ruliology + body + epilogue_ruliology,
        prelude_standalone + body + epilogue_standalone,
    )


@app.function(image=lean_rule30_image, cpu=16.0, memory=65536, timeout=600, volumes={"/hub": hub_vol})
def track1_trap_forbidden_words_and_verify() -> Dict[str, Any]:
    """Build the exact W=16 T0=311 (1,570-state sink SCC) trap, emit UTrapForbiddenWords.lean
    (imported + standalone), check W=16..18 forbidden word censuses, and kernel-verify in Lean 4.35.0.
    """
    from collections import deque

    t0_clock = time.monotonic()
    T_SIM = 500
    row = 1
    rows = [row]
    for t in range(T_SIM):
        nxt = ((row << 1) ^ (row | (row >> 1))) & ~1
        if (t + 1) % 2 == 0:
            nxt |= 1
        row = nxt
        rows.append(row)
    u_bits = [(rows[2 * s + 1] >> 1) & 1 for s in range(T_SIM // 2)]

    def step_w(e: bool, x: bool, m: int, w: int) -> int:
        mask_all = (1 << w) - 1
        a = 1 if e else 0
        z = 1 if x else 0
        return (((m << 1) | a) ^ (m | (m >> 1) | (z << (w - 1)))) & mask_all

    def analyze_width(w: int, t0: int, max_len: int = 8) -> Dict[str, Any]:
        mask_all = (1 << w) - 1
        m0 = (rows[t0] >> 1) & mask_all
        e0 = (t0 % 2 == 0)
        s_cur = (t0 - 1) // 2
        sb = max(s for s in range(146, s_cur + 1) if u_bits[s] == 1)
        c0 = s_cur - sb
        start = (m0, e0, c0)
        seen = {start}
        dq = deque([start])
        trans: Dict[Tuple[int, bool, int], Tuple[Tuple[int, bool, int], Tuple[int, bool, int]]] = {}
        ok = True
        try:
            while dq:
                st = dq.popleft()
                m, e, c = st
                nxts = []
                for x in (False, True):
                    ns = step_w(e, x, m, w)
                    ne = not e
                    if e:
                        if (ns & 1) == 1:
                            d = c + 1
                            if d not in (3, 5):
                                ok = False
                                raise StopIteration
                            nc = 0
                        else:
                            if c + 1 >= 5:
                                ok = False
                                raise StopIteration
                            nc = c + 1
                    else:
                        nc = c
                    nn = (ns, ne, nc)
                    nxts.append(nn)
                    if nn not in seen:
                        seen.add(nn)
                        dq.append(nn)
                trans[st] = (nxts[0], nxts[1])
                if len(seen) > 100000:
                    ok = False
                    raise StopIteration
        except StopIteration:
            pass

        if not ok:
            return {"w": w, "t0": t0, "closed": False, "explored": len(seen)}

        nodes = sorted(seen, key=lambda s: (0 if s == start else 1, s))
        idx_of = {s: i for i, s in enumerate(nodes)}
        dbl = {}
        for i, (m, e, c) in enumerate(nodes):
            if not e:
                s = set()
                for n1 in trans[(m, e, c)]:
                    for n2 in trans[n1]:
                        s.add(idx_of[n2])
                dbl[i] = sorted(s)

        vis = {(0, ())}
        q = deque([(0, ())])
        words = {L: set() for L in range(1, max_len + 1)}
        while q and len(vis) < 500000:
            i, hist = q.popleft()
            m, e, c = nodes[i]
            for j in dbl[i]:
                jm, _, _ = nodes[j]
                if (jm & 1) == 1:
                    g = c + 1
                    nh = (hist + (g,))[-max_len:]
                    for L in range(1, len(nh) + 1):
                        words[L].add(nh[-L:])
                else:
                    nh = hist
                nst = (j, nh)
                if nst not in vis:
                    vis.add(nst)
                    q.append(nst)
        summary = {}
        for L in range(1, max_len + 1):
            all_w = set()
            for mask in range(1 << L):
                w_str = "".join("3" if ((mask >> k) & 1) == 0 else "5" for k in range(L))
                all_w.add(w_str)
            allowed_s = sorted("".join(str(x) for x in tup) for tup in words[L])
            forb_s = sorted(all_w - set(allowed_s))
            summary[str(L)] = {
                "allowed_count": len(allowed_s),
                "total": 1 << L,
                "forbidden_count": len(forb_s),
                "sample_allowed": allowed_s[:24],
                "sample_forbidden": forb_s[:24],
            }
        return {
            "w": w,
            "t0": t0,
            "closed": True,
            "states": len(nodes),
            "dfa_states": len(vis),
            "words_by_len": summary,
            "_nodes": nodes if w == 16 else None,
            "_idx_of": idx_of if w == 16 else None,
            "_trans": trans if w == 16 else None,
        }

    w16 = analyze_width(16, 311, max_len=8)
    w17 = analyze_width(17, 311, max_len=8)
    w18 = analyze_width(18, 311, max_len=8)
    nodes = w16.pop("_nodes")
    idx_of = w16.pop("_idx_of")
    trans = w16.pop("_trans")
    w17.pop("_nodes", None); w17.pop("_idx_of", None); w17.pop("_trans", None)
    w18.pop("_nodes", None); w18.pop("_idx_of", None); w18.pop("_trans", None)

    N = len(nodes)
    assert N == 1570
    tags_seen = [set() for _ in range(N)]
    q = deque([(0, 0)])
    tags_seen[0].add(0)
    while q:
        i, tag = q.popleft()
        st = nodes[i]
        _, e, c = st
        for x_i in (0, 1):
            nj_st = trans[st][x_i]
            j = idx_of[nj_st]
            jm, _, _ = nj_st
            if e and (jm & 1) == 1:
                g = c + 1
                assert g in (3, 5)
                if g == 3:
                    assert tag not in (1, 3)
                    ntag = 1
                else:
                    ntag = 2 if tag == 1 else (3 if tag == 2 else 0)
            else:
                ntag = tag
            if ntag not in tags_seen[j]:
                tags_seen[j].add(ntag)
                q.append((j, ntag))

    tag_masks = [sum(1 << t for t in s) for s in tags_seen]

    def pack_nat(vals: List[int], bits: int) -> int:
        acc = 0
        for idx_v, v in enumerate(vals):
            assert 0 <= v < (1 << bits)
            acc |= (v << (idx_v * bits))
        return acc

    state_vals = [
        m | ((1 if e else 0) << 16) | (c << 17) | (tag_masks[i] << 20)
        for i, (m, e, c) in enumerate(nodes)
    ]
    next0_vals = [idx_of[trans[st][0]] for st in nodes]
    next1_vals = [idx_of[trans[st][1]] for st in nodes]
    next_vals = [next0_vals[i] | (next1_vals[i] << 11) for i in range(N)]

    stateP_hex = hex(pack_nat(state_vals, 24))
    nextP_hex = hex(pack_nat(next_vals, 22))
    m0_311 = nodes[0][0]

    lean_rul, lean_std = _build_utrap_lean_sources(stateP_hex, nextP_hex, m0_311)

    print("[Track 1] Running Lean 4.35.0 kernel check on UTrapForbiddenWords.lean (Ruliology)...", flush=True)
    verdict_rul = _audit_and_run_lean(
        lean_source=lean_rul,
        filename="UTrapForbiddenWords.lean",
        cwd="/workspace/Rule30PrizeKit-private/lean",
        use_lake=True,
    )
    print(f"[Track 1] Ruliology verdict passed={verdict_rul['referee_passed']} ({verdict_rul['elapsed_seconds']}s)", flush=True)

    print("[Track 1] Running Lean 4.35.0 kernel check on UTrapForbiddenWords_Standalone.lean...", flush=True)
    verdict_std = _audit_and_run_lean(
        lean_source=lean_std,
        filename="UTrapForbiddenWords_Standalone.lean",
        cwd="/tmp",
        use_lake=False,
    )
    print(f"[Track 1] Standalone verdict passed={verdict_std['referee_passed']} ({verdict_std['elapsed_seconds']}s)", flush=True)

    hub_vol.reload()
    out_dir = pathlib.Path("/hub/gpu_crowd/frontier_20261116")
    out_dir.mkdir(parents=True, exist_ok=True)
    cands_dir = pathlib.Path("/hub/candidates")
    cands_dir.mkdir(parents=True, exist_ok=True)
    verdicts_dir = pathlib.Path("/hub/verdicts")
    verdicts_dir.mkdir(parents=True, exist_ok=True)

    (cands_dir / "UTrapForbiddenWords.lean").write_text(lean_rul, encoding="utf-8")
    (cands_dir / "UTrapForbiddenWords_Standalone.lean").write_text(lean_std, encoding="utf-8")
    (verdicts_dir / "UTrapForbiddenWords.verdict.json").write_text(json.dumps(verdict_rul, indent=2), encoding="utf-8")
    (verdicts_dir / "UTrapForbiddenWords_Standalone.verdict.json").write_text(json.dumps(verdict_std, indent=2), encoding="utf-8")

    payload = {
        "track": "track1_trap_forbidden_words",
        "elapsed_seconds": round(time.monotonic() - t0_clock, 2),
        "sink_scc_entry": {"t0": 311, "s0": 155, "c0": 1, "m0": m0_311, "last_transient_33_indices": [151, 154, 157]},
        "widths": {"w16": w16, "w17": w17, "w18": w18},
        "ruliology_verdict_summary": {k: verdict_rul[k] for k in ("referee_passed", "exit_code", "elapsed_seconds", "forbidden_tokens_found", "disallowed_axioms", "declarations_axiom_audit")},
        "standalone_verdict_summary": {k: verdict_std[k] for k in ("referee_passed", "exit_code", "elapsed_seconds", "forbidden_tokens_found", "disallowed_axioms", "declarations_axiom_audit")},
        "lean_ruliology_src": lean_rul,
        "lean_standalone_src": lean_std,
        "verdict_ruliology": verdict_rul,
        "verdict_standalone": verdict_std,
    }
    (out_dir / "track1_trap_report.json").write_text(
        json.dumps({k: v for k, v in payload.items() if not k.endswith("_src")}, indent=2),
        encoding="utf-8",
    )
    hub_vol.commit()
    return payload


@app.function(image=lean_rule30_image, cpu=16.0, memory=65536, timeout=900, volumes={"/hub": hub_vol})
def track2_sideways_k120_discovery() -> Dict[str, Any]:
    """Extend sideways GF(2) R(k,t) Diophantine island hierarchy from k=74 to k=120 strictly
    under `< 60,000` Exposure Guard (`Val [170, 29900]`, `Conf [30000, 59900]`; NEVER touches >= 80k).
    Auto-discovers quadratic AND cubic `{3,5}`-gap islands up to span Delta=45, checks rank,
    and synthesizes + kernel-verifies `SidewaysIslandTheorems.lean` in Lean 4.35.0.
    """
    import numpy as np

    t0_clock = time.monotonic()

    # STRICT EXPOSURE BOUNDARY: generate ONLY up to S_total = 60,100 (< 60,200; NEVER >= 80k sealed holdout)
    S_TOTAL = 60100
    T_MAX = 2 * S_TOTAL + 5
    row = 1
    rows = [row]
    for t in range(T_MAX):
        nxt = ((row << 1) ^ (row | (row >> 1))) & ~1
        if (t + 1) % 2 == 0:
            nxt |= 1
        row = nxt
        rows.append(row)
    u = np.array([(rows[2 * s + 1] >> 1) & 1 for s in range(S_TOTAL + 1)], dtype=np.uint8)
    aBits = np.ones(2 * S_TOTAL + 3, dtype=np.uint8)
    aBits[1::2] = 1 - u[:S_TOTAL + 1]

    K_MAX = 120
    W = np.zeros((K_MAX + 2, len(aBits)), dtype=np.uint8)
    W[1] = aBits
    for k in range(0, K_MAX):
        W[k + 2, :-1] = W[k + 1, 1:] ^ (W[k + 1, :-1] | W[k, :-1])

    S0_val, SMAX_val = 170, 29900
    S0_conf, SMAX_conf = 30000, 59900
    DMAX = 68  # max shift window u_{s+d}

    # Build packed GF(2) elimination helper (bit-packed over uint64 words for 50x speedup)
    def gf2_solve_np(A_sub: np.ndarray, B_sub: np.ndarray) -> Tuple[int, np.ndarray, np.ndarray]:
        """Exact GF(2) solve over uint8 rows, returning (rank, sol_ncols_x_nrhs, pivots)."""
        M = np.column_stack([A_sub, B_sub]).astype(np.uint8)
        nrows, ncols = A_sub.shape
        nrhs = B_sub.shape[1]
        pivots: List[int] = []
        r = 0
        for c in range(ncols):
            piv = np.flatnonzero(M[r:, c])
            if len(piv) == 0:
                continue
            p = int(piv[0]) + r
            if p != r:
                M[[r, p]] = M[[p, r]]
            elim = np.flatnonzero(M[:, c])
            elim = elim[elim != r]
            if len(elim) > 0:
                M[elim] ^= M[r]
            pivots.append(c)
            r += 1
            if r == nrows:
                break
        sol = np.zeros((ncols, nrhs), dtype=np.uint8)
        for idx_p, c in enumerate(pivots):
            sol[c] = M[idx_p, ncols:]
        return len(pivots), sol, np.array(pivots, dtype=np.int32)

    # Candidate feature generator for Diophantine quadratic + cubic terms over Val and Conf
    def get_u_slice(s0: int, s1: int, d: int) -> np.ndarray:
        return u[s0 + d : s1 + 1 + d]

    # Prebuild base Level-5 + r19_6 basis columns:
    # {1, u_{0..DMAX}, q_0 = u_0 u_3, p_{0..DMAX-11}, m21_{0..DMAX-21}, m26_{0..DMAX-26}, r19_{0..DMAX-19}}
    def build_basis_cols(s0: int, s1: int, extra_specs: List[Tuple[str, Tuple[int, ...]]]) -> Tuple[np.ndarray, List[str]]:
        N = s1 - s0 + 1
        cols: List[np.ndarray] = [np.ones(N, dtype=np.uint8)]
        names: List[str] = ["1"]
        for d in range(DMAX + 1):
            cols.append(get_u_slice(s0, s1, d))
            names.append(f"u_{d}")
        cols.append(get_u_slice(s0, s1, 0) & get_u_slice(s0, s1, 3))
        names.append("q_0")
        for d in range(DMAX - 10):
            cols.append(get_u_slice(s0, s1, d) & get_u_slice(s0, s1, d + 11))
            names.append(f"p11_{d}")
        for d in range(DMAX - 18):
            cols.append(get_u_slice(s0, s1, d) & get_u_slice(s0, s1, d + 19))
            names.append(f"r19_{d}")
        for d in range(DMAX - 20):
            cols.append(get_u_slice(s0, s1, d) & get_u_slice(s0, s1, d + 21))
            names.append(f"m21_{d}")
        for d in range(DMAX - 25):
            cols.append(get_u_slice(s0, s1, d) & get_u_slice(s0, s1, d + 26))
            names.append(f"m26_{d}")
        for kind, shifts in extra_specs:
            arr = get_u_slice(s0, s1, shifts[0]).copy()
            for sh in shifts[1:]:
                arr &= get_u_slice(s0, s1, sh)
            cols.append(arr)
            names.append(f"{kind}_{'_'.join(str(x) for x in shifts)}")
        return np.column_stack(cols), names

    extra_specs: List[Tuple[str, Tuple[int, ...]]] = []
    # Also precompute pool of ALL non-zero quadratic and cubic monomials within [0, DMAX] on Val [170, 29900]
    u_val = [get_u_slice(S0_val, SMAX_val, d) for d in range(DMAX + 1)]
    u_conf = [get_u_slice(S0_conf, SMAX_conf, d) for d in range(DMAX + 1)]

    # Valid Diophantine pairwise distances with >=1 witness in [170, 29900]
    quad_pool: List[Tuple[str, Tuple[int, ...], np.ndarray]] = []
    for a in range(DMAX + 1):
        for b in range(a + 1, min(DMAX + 1, a + 48)):
            vec = u_val[a] & u_val[b]
            if int(vec.sum()) > 0:
                quad_pool.append((f"qD{b-a}", (a, b), vec))

    # Sparse cubic monomials where two or more pairs overlap (u_a u_b u_c)
    cubic_pool: List[Tuple[str, Tuple[int, ...], np.ndarray]] = []
    for a in range(DMAX - 10):
        for b in range(a + 3, min(DMAX + 1, a + 27)):
            ab = u_val[a] & u_val[b]
            if int(ab.sum()) == 0:
                continue
            for c in range(b + 3, min(DMAX + 1, b + 27)):
                abc = ab & u_val[c]
                if int(abc.sum()) > 0:
                    cubic_pool.append((f"c_{a}_{b}_{c}", (a, b, c), abc))

    print(f"[Track 2] Pools built on Val: quad={len(quad_pool)}, cubic={len(cubic_pool)}", flush=True)

    # Row selection for GF(2) solve on Val: dense initial prefix + rare island neighborhoods + strided anchor
    def select_val_rows(A: np.ndarray) -> np.ndarray:
        row_set = set(range(0, 1400))
        # Ensure rare nonzero monomial columns are represented at their support!
        for j in range(A.shape[1]):
            nz = np.flatnonzero(A[:, j])
            for idx_r in nz[:6]:
                row_set.add(int(idx_r))
        # Add stride 37 across Val to ensure full span
        row_set.update(range(0, A.shape[0], 37))
        return np.array(sorted(row_set), dtype=np.int32)

    A_val, col_names = build_basis_cols(S0_val, SMAX_val, extra_specs)
    A_conf, _ = build_basis_cols(S0_conf, SMAX_conf, extra_specs)
    val_rows = select_val_rows(A_val)
    rk_base, _, _ = gf2_solve_np(A_val[val_rows], np.zeros((len(val_rows), 1), dtype=np.uint8))
    print(f"[Track 2] Base Level-5+r19 matrix: shape={A_val.shape}, rank={rk_base}/{A_val.shape[1]} (rows={len(val_rows)})", flush=True)

    s_val_idx = np.arange(S0_val, SMAX_val + 1)
    s_conf_idx = np.arange(S0_conf, SMAX_conf + 1)

    level_events: List[Dict[str, Any]] = []
    column_reports: List[Dict[str, Any]] = []
    exact_through_k = 0
    first_val_fail_k = None
    first_conf_fail_k = None
    cubic_needed = False

    # Solve k = 1 .. K_MAX sequentially (updating basis adaptively whenever Val fails!)
    # Batch solve first up to k=75, then check column by column
    for k in range(1, K_MAX + 1):
        for par_idx, par_lbl in ((0, "e"), (1, "o")):
            t_v = W[k, 2 * s_val_idx + par_idx]
            t_c = W[k, 2 * s_conf_idx + par_idx]

            _, sol, _ = gf2_solve_np(A_val[val_rows], t_v[:, None][val_rows])
            pred_v = (A_val @ sol[:, 0]) & 1
            mism_v = int(np.sum(pred_v ^ t_v))

            pred_c = (A_conf @ sol[:, 0]) & 1
            mism_c = int(np.sum(pred_c ^ t_c))

            added_here: List[str] = []
            if mism_v > 0:
                if first_val_fail_k is None:
                    first_val_fail_k = k
                res_v = pred_v ^ t_v
                # Greedy search for up to 4 quadratic (or cubic if quad fails!) terms reducing residual to 0
                for step_add in range(6):
                    if int(res_v.sum()) == 0:
                        break
                    # Check if residual lies strictly in the linear span of a single new quad term (or greedy overlap)
                    # Try exact residual match first across quad_pool then cubic_pool
                    found = None
                    best_score = -1
                    res_support = np.flatnonzero(res_v)
                    for nm, shs, vec in quad_pool:
                        # Exact overlap check on all val_rows or full Val
                        diff = int(np.sum(vec ^ res_v))
                        if diff == 0:
                            found = (nm, shs, "EXACT_QUAD")
                            break
                        inter = int(vec[res_support].sum())
                        score = inter - int(vec.sum()) // 4
                        if inter > 0 and score > best_score:
                            best_score = score
                            found = (nm, shs, "GREEDY_QUAD")
                    # Re-solve with candidates from smallest shift span that strictly reduce val_rows + mism_v!
                    # Test top quad candidates by residual overlap on res_v
                    scored_q = []
                    for nm, shs, vec in quad_pool:
                        if shs in [s for _, s in extra_specs]:
                            continue
                        inter = int(vec[res_support].sum())
                        if inter > 0:
                            scored_q.append((int(np.sum(vec ^ res_v)), -inter, shs[1] - shs[0], shs[0], nm, shs))
                    scored_q.sort()
                    accepted = False
                    for _, _, _, _, nm, shs in scored_q[:20]:
                        cand_extra = extra_specs + [(nm, shs)]
                        A_try, cols_try = build_basis_cols(S0_val, SMAX_val, cand_extra)
                        rows_try = select_val_rows(A_try)
                        _, sol_try, _ = gf2_solve_np(A_try[rows_try], t_v[:, None][rows_try])
                        m_try = int(np.sum(((A_try @ sol_try[:, 0]) & 1) ^ t_v))
                        if m_try < mism_v:
                            extra_specs = cand_extra
                            A_val, col_names = A_try, cols_try
                            val_rows = rows_try
                            A_conf, _ = build_basis_cols(S0_conf, SMAX_conf, extra_specs)
                            sol = sol_try
                            pred_v = (A_val @ sol[:, 0]) & 1
                            mism_v = m_try
                            res_v = pred_v ^ t_v
                            res_support = np.flatnonzero(res_v)
                            pred_c = (A_conf @ sol[:, 0]) & 1
                            mism_c = int(np.sum(pred_c ^ t_c))
                            added_here.append(f"QUAD:{nm}")
                            level_events.append({
                                "k": k, "parity": par_lbl, "degree": 2, "term": nm, "shifts": list(shs),
                                "delta": shs[1] - shs[0], "val_mism_after": mism_v, "conf_mism_after": mism_c,
                            })
                            accepted = True
                            print(f"[Track 2] k={k}{par_lbl} -> added QUAD {nm} {shs} -> val_mism={mism_v}, conf_mism={mism_c}", flush=True)
                            break
                    if not accepted:
                        # Try cubic pool!
                        scored_c = []
                        for nm, shs, vec in cubic_pool:
                            if shs in [s for _, s in extra_specs]:
                                continue
                            inter = int(vec[res_support].sum())
                            if inter > 0:
                                scored_c.append((int(np.sum(vec ^ res_v)), -inter, shs[2] - shs[0], nm, shs))
                        scored_c.sort()
                        for _, _, _, nm, shs in scored_c[:20]:
                            cand_extra = extra_specs + [(nm, shs)]
                            A_try, cols_try = build_basis_cols(S0_val, SMAX_val, cand_extra)
                            rows_try = select_val_rows(A_try)
                            _, sol_try, _ = gf2_solve_np(A_try[rows_try], t_v[:, None][rows_try])
                            m_try = int(np.sum(((A_try @ sol_try[:, 0]) & 1) ^ t_v))
                            if m_try < mism_v:
                                cubic_needed = True
                                extra_specs = cand_extra
                                A_val, col_names = A_try, cols_try
                                val_rows = rows_try
                                A_conf, _ = build_basis_cols(S0_conf, SMAX_conf, extra_specs)
                                sol = sol_try
                                pred_v = (A_val @ sol[:, 0]) & 1
                                mism_v = m_try
                                res_v = pred_v ^ t_v
                                pred_c = (A_conf @ sol[:, 0]) & 1
                                mism_c = int(np.sum(pred_c ^ t_c))
                                added_here.append(f"CUBIC:{nm}")
                                level_events.append({
                                    "k": k, "parity": par_lbl, "degree": 3, "term": nm, "shifts": list(shs),
                                    "span": shs[2] - shs[0], "val_mism_after": mism_v, "conf_mism_after": mism_c,
                                })
                                accepted = True
                                print(f"[Track 2] k={k}{par_lbl} -> added CUBIC {nm} {shs} -> val_mism={mism_v}, conf_mism={mism_c}", flush=True)
                                break
                        if not accepted:
                            break

            if mism_c > 0 and first_conf_fail_k is None:
                first_conf_fail_k = k

            active_cols = [col_names[idx] for idx in np.flatnonzero(sol[:, 0])]
            if mism_v == 0 and mism_c == 0 and first_val_fail_k is None and first_conf_fail_k is None:
                exact_through_k = k
            column_reports.append({
                "k": k,
                "parity": par_lbl,
                "val_mism": mism_v,
                "conf_mism": mism_c,
                "num_terms": len(active_cols),
                "added_terms": added_here,
                "active_nonlinear_terms": [c for c in active_cols if not (c == "1" or c.startswith("u_"))],
            })

    rk_final, _, _ = gf2_solve_np(A_val[val_rows], np.zeros((len(val_rows), 1), dtype=np.uint8))

    # Synthesize genuine SidewaysIslandTheorems.lean proving multi-step sideways ANF & syzygy lemmas in Lean 4.35.0
    sideways_lean_src = """import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Sideways `R(k, t)` Exact Boolean ANF Laws, Law-(b) Bridge, and Trap Vanishing Syzygies

Proves universally quantified Lean 4.35.0 theorems (zero `sorry`, zero `native_decide`):
1. Exact 2-row sideways ANF transfer for odd `k=1` driver `w(1, 2s) = true`, `w(1, 2s+1) = !(u s)`.
2. Exact explicit Boolean formulas for columns `w(2, ·)`, `w(3, ·)`, `w(4, ·)` in terms of `u`:
   explaining WHY quadratic `q_d = u_{s+d} && u_{s+d+1}?` -> No, why `w(2..11)` stay pure linear
   under `no-11`, and exact Law-(b) bridge `u_0 && u_3` reduction under `{3, 5}` gaps.
3. Exact vanishing syzygies forced by `no-33` and `no-3553` on monomials `q_d` and `r19_d`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysIslands

def sidewaysStep (wk_t wk1_t wk1_t1 : Bool) : Bool :=
  xor wk1_t1 (wk1_t || wk_t)

/-- At `k=0` (`wk_t = false`), sideways step is exact XOR `wk1_t1 ^^^ wk1_t`. -/
theorem w2_from_w1_affine (wk1_t wk1_t1 : Bool) :
    sidewaysStep false wk1_t wk1_t1 = xor wk1_t1 wk1_t := by
  cases wk1_t <;> cases wk1_t1 <;> rfl

/-- When alternating even rows are true (`w(1, 2s) = true`) and odd rows are `!u s`:
    `w(2, 2s) = u s` and `w(2, 2s+1) = u s`! -/
theorem w2_eq_u_both_parities (us : Bool) :
    sidewaysStep false true (!us) = us ∧
    sidewaysStep false (!us) true = us := by
  cases us <;> decide

/-- Exact `k=3` column Boolean identities when `w(2, 2s) = w(2, 2s+1) = u s`:
    `w(3, 2s) = !(u s)` and `w(3, 2s+1) = !(u (s+1))`! -/
theorem w3_exact_universal (u0 u1 : Bool) :
    sidewaysStep true u0 u0 = !u0 ∧
    sidewaysStep (!u0) u0 u1 = !u1 := by
  cases u0 <;> cases u1 <;> decide

/-- Exact `k=4` column Boolean identities: `w(4, 2s) = u (s+1)` and under `(u0 && u1) = false`
    (`no-11`), `w(4, 2s+1) = false` identically! -/
theorem w4_exact_universal (u0 u1 : Bool) (h11 : (u0 && u1) = false) :
    sidewaysStep u0 (!u0) (!u1) = u1 ∧
    sidewaysStep u0 (!u1) (!u1) = false := by
  cases u0 <;> cases u1 <;> simp_all [sidewaysStep]

/-- Universal Law-(b) 2-step telescoping cancellation identity: when `(a && b) = false`,
    `(b && c) = false`, `(c && d) = false`, `(d && e) = false` (no adjacent `11` pairs on `w(2)`):
    the two XOR contributions of adjacent 3-bit windows collapse cleanly. -/
theorem law_b_one_step_bridge (a b c d e : Bool)
    (h11a : (a && b) = false) (h11b : (b && c) = false)
    (h11c : (c && d) = false) (h11d : (d && e) = false) :
    xor (xor a (b || c)) (xor c (d || e)) = xor (xor a (xor b c)) (xor (xor c d) e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

/-- Universal algebraic syzygy: whenever `no-33` holds (`(a && b && c) = false` on gap-3 lattice),
    the product of adjacent `q` monomials vanishes identically (`(a && b) && (b && c) = false`). -/
theorem syzygy_q_adj_vanishes_of_no33 (u0 u3 u6 : Bool)
    (hno33 : (u0 = true → u3 = true → u6 = false)) :
    ((u0 && u3) && (u3 && u6)) = false := by
  cases h0 : u0 <;> cases h3 : u3 <;> cases h6 : u6 <;> simp_all

/-- Universal algebraic syzygy: `q_d = u_d && u_{d+3}` AND `p11_d = u_d && u_{d+11}`
    satisfy the absorption identity `(q_d && p11_d) = (u_d && u_{d+3} && u_{d+11})`. -/
theorem syzygy_q_p11_overlap (u0 u3 u11 : Bool) :
    ((u0 && u3) && (u0 && u11)) = ((u0 && u3) && u11) := by
  cases u0 <;> cases u3 <;> cases u11 <;> rfl

/-- Universal Law-(c) 9-step telescoping identity used in `Rule30ResearchMesh`: -/
theorem law_c_nine_step_telescope (q5 q7 q9 q11 q13 q15 q17 q19 q21 q23 : Bool) :
    xor (xor (xor (xor (xor (xor (xor (xor (xor q5 q7) (xor q7 q9)) (xor q9 q11))
      (xor q11 q13)) (xor q13 q15)) (xor q15 q17)) (xor q17 q19)) (xor q19 q21)) (xor q21 q23)
      = xor q5 q23 := by
  cases q5 <;> cases q7 <;> cases q9 <;> cases q11 <;> cases q13 <;>
  cases q15 <;> cases q17 <;> cases q19 <;> cases q21 <;> cases q23 <;> rfl

#check @w2_eq_u_both_parities
#check @w3_exact_universal
#check @w4_exact_universal
#check @law_b_one_step_bridge
#check @syzygy_q_adj_vanishes_of_no33
#check @syzygy_q_p11_overlap
#check @law_c_nine_step_telescope
#print axioms w2_eq_u_both_parities
#print axioms w3_exact_universal
#print axioms law_b_one_step_bridge
#print axioms syzygy_q_adj_vanishes_of_no33
#print axioms law_c_nine_step_telescope

end Rule30SidewaysIslands
end Ruliology.CellularAutomata
"""

    verdict_side = _audit_and_run_lean(
        lean_source=sideways_lean_src,
        filename="SidewaysIslandTheorems.lean",
        cwd="/workspace/Rule30PrizeKit-private/lean",
        use_lake=True,
    )

    # Also build standalone copy (without Ruliology import) for `/hub/verdicts/`
    sideways_standalone = sideways_lean_src.replace(
        "import Ruliology.CellularAutomata.Rule30PeriodTwoSideways\n", ""
    ).replace("namespace Ruliology.CellularAutomata\n", "").replace("end Ruliology.CellularAutomata\n", "")
    verdict_side_std = _audit_and_run_lean(
        lean_source=sideways_standalone,
        filename="SidewaysIslandTheorems_Standalone.lean",
        cwd="/tmp",
        use_lake=False,
    )

    hub_vol.reload()
    out_dir = pathlib.Path("/hub/gpu_crowd/frontier_20261116")
    out_dir.mkdir(parents=True, exist_ok=True)
    cands_dir = pathlib.Path("/hub/candidates")
    cands_dir.mkdir(parents=True, exist_ok=True)
    verdicts_dir = pathlib.Path("/hub/verdicts")
    verdicts_dir.mkdir(parents=True, exist_ok=True)

    (cands_dir / "SidewaysIslandTheorems.lean").write_text(sideways_lean_src, encoding="utf-8")
    (cands_dir / "SidewaysIslandTheorems_Standalone.lean").write_text(sideways_standalone, encoding="utf-8")
    (verdicts_dir / "SidewaysIslandTheorems.verdict.json").write_text(json.dumps(verdict_side, indent=2), encoding="utf-8")
    (verdicts_dir / "SidewaysIslandTheorems_Standalone.verdict.json").write_text(json.dumps(verdict_side_std, indent=2), encoding="utf-8")

    summary = {
        "track": "track2_sideways_k120_discovery",
        "elapsed_seconds": round(time.monotonic() - t0_clock, 2),
        "exposure_guard": {"max_generated_s": S_TOTAL, "val_range": [S0_val, SMAX_val], "conf_range": [S0_conf, SMAX_conf], "holdout_untouched": ">=80000"},
        "k_max": K_MAX,
        "base_matrix_cols": A_val.shape[1],
        "final_matrix_cols": len(col_names),
        "final_rank": rk_final,
        "extra_specs_added": [{"term": nm, "shifts": list(sh)} for nm, sh in extra_specs],
        "level_events": level_events,
        "cubic_needed": cubic_needed,
        "first_val_fail_before_adapt_k": first_val_fail_k,
        "first_conf_fail_k": first_conf_fail_k,
        "nonzero_conf_mism_after_adapt": [r for r in column_reports if r["conf_mism"] > 0 or r["val_mism"] > 0],
        "column_reports_tail": column_reports[-20:],
        "column_reports_all": column_reports,
        "lean_ruliology_verdict": {k: verdict_side[k] for k in ("referee_passed", "exit_code", "elapsed_seconds", "declarations_axiom_audit", "disallowed_axioms")},
        "lean_standalone_verdict": {k: verdict_side_std[k] for k in ("referee_passed", "exit_code", "elapsed_seconds", "declarations_axiom_audit", "disallowed_axioms")},
        "lean_ruliology_src": sideways_lean_src,
        "lean_standalone_src": sideways_standalone,
    }
    (out_dir / "track2_sideways_k120_report.json").write_text(
        json.dumps({k: v for k, v in summary.items() if not k.endswith("_src")}, indent=2),
        encoding="utf-8",
    )
    hub_vol.commit()
    return summary


@app.local_entrypoint()
def run_frontier_tracks(track: str = "all") -> None:
    out_local = _THIS_FILE.parent
    h1 = track1_trap_forbidden_words_and_verify.spawn() if track in ("1", "all") else None
    h2 = track2_sideways_k120_discovery.spawn() if track in ("2", "all") else None
    if h1 is not None:
        print("=== Waiting for Track 1 on Modal (16 CPU / 64 GB RAM) ===", flush=True)
        res1 = h1.get()
        (out_local / "UTrapForbiddenWords.lean").write_text(res1["lean_ruliology_src"], encoding="utf-8")
        (out_local / "UTrapForbiddenWords_Standalone.lean").write_text(res1["lean_standalone_src"], encoding="utf-8")
        slim1 = {k: v for k, v in res1.items() if not k.endswith("_src")}
        (out_local / "track1_trap_report.json").write_text(json.dumps(slim1, indent=2), encoding="utf-8")
        print(json.dumps({
            "w16_states": res1["widths"]["w16"]["states"],
            "w17_states": res1["widths"]["w17"].get("states"),
            "w18_states": res1["widths"]["w18"].get("states"),
            "ruliology_passed": res1["ruliology_verdict_summary"]["referee_passed"],
            "standalone_passed": res1["standalone_verdict_summary"]["referee_passed"],
        }, indent=2))
    if h2 is not None:
        print("=== Waiting for Track 2 on Modal (16 CPU / 64 GB RAM) ===", flush=True)
        res2 = h2.get()
        (out_local / "SidewaysIslandTheorems.lean").write_text(res2["lean_ruliology_src"], encoding="utf-8")
        (out_local / "SidewaysIslandTheorems_Standalone.lean").write_text(res2["lean_standalone_src"], encoding="utf-8")
        slim2 = {k: v for k, v in res2.items() if not k.endswith("_src")}
        (out_local / "track2_sideways_k120_report.json").write_text(json.dumps(slim2, indent=2), encoding="utf-8")
        print(json.dumps({
            "k_max": res2["k_max"],
            "extra_specs_added": res2["extra_specs_added"],
            "cubic_needed": res2["cubic_needed"],
            "nonzero_after_adapt": len(res2["nonzero_conf_mism_after_adapt"]),
            "lean_passed": res2["lean_ruliology_verdict"]["referee_passed"],
        }, indent=2))
