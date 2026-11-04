import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified Support Bound `W ≥ 599`, Single-Defect Period-7 Control `uHat`, and Sideways Defect Coalescence

This file extends the Milestone 4 clock certificate (`EmptyRightClockWindow274.lean`) with
the Milestone 5 (Candidate 5B) controlled defect-propagation results:

1. **Quadratic-Time Sideways Reconstruction Evaluator (`stepReconCol` / `traceReconZero`)**:
   Verified against `Rule30ZeroBoundary.recon`, `lam`, `Theta`, and `Rule30PeriodTwoSideways.Psi`.
2. **Certified Support Exclusion Below `599`**:
   - `Psi_empty_599_eq_true : Psi empty 599 = true`
   - `Psi_empty_last_black_ge_599`: any last black cell `m` of `Psi empty` satisfies `599 ≤ m`.
   - `not_Psi_empty_supported_below_599`: for every `W < 599`, `¬ (∀ k, W < k → Psi empty k = false)`.
3. **Single-Defect Period-7 Control (`uHat`) vs. Actual (`u empty`)**:
   - `u_empty_eq_uHat_upto_152 : ∀ s ≤ 152, u empty s = uHat s`
   - `u_empty_153_ne_uHat_153 : u empty 153 ≠ uHat 153` (`false` vs `true`)
   - `Psi_empty_eq_Theta_bnot_uHat_upto_307 : ∀ k ≤ 307, Psi empty k = Theta (fun s => !uHat s) k`
     (via `Rule30ZeroBoundary.Theta_dep`)
   - `Psi_empty_308_ne_Theta_bnot_uHat_308 : Psi empty 308 ≠ Theta (fun s => !uHat s) 308` (`true` vs `false`)
4. **Unconditional Sideways Coalescence of the `s = 0` Defect**:
   - `Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven : ∀ k, 7 ≤ k → Theta (fun s => !uHat s) k = Theta (fun s => !uPer7 s) k`
   - `Psi_empty_eq_Theta_bnot_uPer7_window_7_307 : ∀ k, 7 ≤ k → k ≤ 307 → Psi empty k = Theta (fun s => !uPer7 s) k`
-/

namespace Ruliology.CellularAutomata
namespace Rule30EmptyRightDefectControl599

open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoCoupled
open Rule30Ether (drv drv_col0 drv_init)
open Rule30PeriodTwoSideways

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## Section 1: Linear-Step Evaluators for `drv` and `recon` -/

/-- Build `[f p, f (p + 1), ..., f (p + n - 1)]`. -/
def buildRow (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | p, n + 1 => f p :: buildRow f (p + 1) n

theorem buildRow_getD (f : Nat → Bool) : ∀ (p n i : Nat),
    i < n → (buildRow f p n).getD i false = f (p + i)
  | _, 0, _, hi => by omega
  | p, _ + 1, 0, _ => by simp [buildRow]
  | p, n + 1, i + 1, hi => by
    change (buildRow f (p + 1) n).getD i false = f (p + (i + 1))
    rw [buildRow_getD f (p + 1) n i (by omega), show p + 1 + i = p + (i + 1) by omega]

theorem buildRow_getD_zero (f : Nat → Bool) (p m : Nat) :
    (buildRow f p (m + 1)).getD 0 false = f p := rfl

theorem buildRow_getD_one (f : Nat → Bool) (p m : Nat) :
    (buildRow f p (m + 2)).getD 1 false = f (p + 1) := rfl

/-- Apply `rule` across adjacent triples of a row. -/
def stepTail : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepTail (b :: c :: rest)
  | _ => []

/-- One time step of a finite prefix of `drv c x`, given the next boundary bit `cNext`. -/
def stepRow (cNext : Bool) (row : List Bool) : List Bool :=
  cNext :: stepTail row

/-- Record column `1` (`row.getD 1 false`) over `k` successive steps starting at time `t`. -/
def traceCol1 (c : Nat → Bool) : Nat → Nat → List Bool → List Bool
  | _, 0, _ => []
  | t, k + 1, row =>
    row.getD 1 false :: traceCol1 c (t + 1) k (stepRow (c (t + 1)) row)

theorem stepTail_buildRow (f : Nat → Bool) : ∀ (p m : Nat),
    stepTail (buildRow f p (m + 2)) =
      buildRow (fun q => rule (f q) (f (q + 1)) (f (q + 2))) p m
  | _, 0 => rfl
  | p, m + 1 => by
    change rule (f p) (f (p + 1)) (f (p + 2)) ::
        stepTail (buildRow f (p + 1) (m + 2)) =
      rule (f p) (f (p + 1)) (f (p + 2)) ::
        buildRow (fun q => rule (f q) (f (q + 1)) (f (q + 2))) (p + 1) m
    rw [stepTail_buildRow f (p + 1) m]

theorem buildRow_drv_succ (c x : Nat → Bool) (t : Nat) : ∀ (p m : Nat),
    buildRow (fun q => rule (drv c x t q) (drv c x t (q + 1)) (drv c x t (q + 2))) p m =
      buildRow (drv c x (t + 1)) (p + 1) m
  | _, 0 => rfl
  | p, m + 1 => by
    change rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2)) ::
        buildRow (fun q => rule (drv c x t q) (drv c x t (q + 1)) (drv c x t (q + 2))) (p + 1) m =
      drv c x (t + 1) (p + 1) :: buildRow (drv c x (t + 1)) (p + 2) m
    rw [buildRow_drv_succ c x t (p + 1) m]
    rfl

theorem stepRow_buildRow_drv (c x : Nat → Bool) (t m : Nat) :
    stepRow (c (t + 1)) (buildRow (drv c x t) 0 (m + 2)) =
      buildRow (drv c x (t + 1)) 0 (m + 1) := by
  unfold stepRow
  rw [stepTail_buildRow (drv c x t) 0 m, buildRow_drv_succ c x t 0 m]
  rfl

theorem traceCol1_buildRow_drv (c x : Nat → Bool) : ∀ (t k m : Nat),
    k ≤ m →
    traceCol1 c t k (buildRow (drv c x t) 0 (m + 2)) =
      buildRow (fun τ => drv c x τ 1) t k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, hk => by omega
  | t, k + 1, m + 1, hk => by
    unfold traceCol1
    rw [buildRow_getD_one (drv c x t) 0 (m + 1), Nat.zero_add,
      stepRow_buildRow_drv c x t (m + 1),
      traceCol1_buildRow_drv c x (t + 1) k m (by omega)]
    rfl

theorem buildRow_drv_zero (c x : Nat → Bool) : ∀ (p m : Nat),
    1 ≤ p → buildRow (drv c x 0) p m = buildRow x p m
  | _, 0, _ => rfl
  | p, m + 1, hp => by
    unfold buildRow
    rw [drv_init c x p hp, buildRow_drv_zero c x (p + 1) m (by omega)]

theorem buildRow_drv_zero_head (c x : Nat → Bool) (m : Nat) :
    buildRow (drv c x 0) 0 (m + 1) = c 0 :: buildRow x 1 m := by
  change drv c x 0 0 :: buildRow (drv c x 0) 1 m = c 0 :: buildRow x 1 m
  rw [drv_col0 c x 0, buildRow_drv_zero c x 1 m (by omega)]

theorem buildRow_const_false : ∀ (p m : Nat),
    buildRow (fun _ => false) p m = List.replicate m false
  | _, 0 => rfl
  | p, m + 1 => by
    change false :: buildRow (fun _ => false) (p + 1) m = false :: List.replicate m false
    rw [buildRow_const_false (p + 1) m]

/-! ## Section 2: Sideways Column Evaluator for `Rule30ZeroBoundary.recon` and `lam` -/

/-- One depth step of `recon`: given `curr = recon a (k + 1)` and `prev = recon a k`,
    compute `recon a (k + 2)` via `xor c1 (c0 || p0)`. -/
def stepReconCol : List Bool → List Bool → List Bool
  | c0 :: c1 :: cs, p0 :: ps =>
      xor c1 (c0 || p0) :: stepReconCol (c1 :: cs) ps
  | _, _ => []

/-- Record `lam a (k + 1) = recon a (k + 1) 0` over `n` successive depths. -/
def traceReconZero : Nat → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | n + 1, curr, prev =>
      curr.getD 0 false :: traceReconZero n (stepReconCol curr prev) curr

theorem stepReconCol_buildRow (a : Nat → Bool) (k : Nat) : ∀ (t m : Nat),
    stepReconCol (buildRow (recon a (k + 1)) t (m + 1)) (buildRow (recon a k) t (m + 2)) =
      buildRow (recon a (k + 2)) t m
  | _, 0 => rfl
  | t, m + 1 => by
    change xor (recon a (k + 1) (t + 1)) (recon a (k + 1) t || recon a k t) ::
        stepReconCol (buildRow (recon a (k + 1)) (t + 1) (m + 1)) (buildRow (recon a k) (t + 1) (m + 2)) =
      recon a (k + 2) t :: buildRow (recon a (k + 2)) (t + 1) m
    rw [stepReconCol_buildRow a k (t + 1) m]
    rfl

theorem traceReconZero_buildRow (a : Nat → Bool) : ∀ (k n m : Nat),
    n ≤ m →
    traceReconZero n (buildRow (recon a (k + 1)) 0 (m + 1)) (buildRow (recon a k) 0 (m + 2)) =
      buildRow (lam a) (k + 1) n
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, hn => by omega
  | k, n + 1, m + 1, hn => by
    unfold traceReconZero
    rw [buildRow_getD_zero (recon a (k + 1)) 0 (m + 1),
      stepReconCol_buildRow a k 0 (m + 1),
      traceReconZero_buildRow a (k + 1) n m (by omega)]
    rfl

/-- Convert `[g (2*s), g (2*s + 1), ...]` into `[true, !g (2*s + 1), ...]`. -/
def toAltNotPairs : List Bool → List Bool
  | _ :: b :: rest => true :: (!b) :: toAltNotPairs rest
  | [_] => [true]
  | [] => []

theorem toAltNotPairs_buildRow_col1 : ∀ (s n : Nat),
    toAltNotPairs (buildRow (fun t => drv altCol empty t 1) (2 * s) (2 * n)) =
      buildRow (alt (fun j => !u empty j)) (2 * s) (2 * n)
  | _, 0 => rfl
  | s, n + 1 => by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    change true :: (!drv altCol empty (2 * s + 1) 1) ::
        toAltNotPairs (buildRow (fun t => drv altCol empty t 1) (2 * s + 2) (2 * n)) =
      alt (fun j => !u empty j) (2 * s) ::
        alt (fun j => !u empty j) (2 * s + 1) ::
        buildRow (alt (fun j => !u empty j)) (2 * s + 2) (2 * n)
    rw [alt_even (fun j => !u empty j) s,
      alt_odd (fun j => !u empty j) s,
      show 2 * s + 2 = 2 * (s + 1) by omega,
      toAltNotPairs_buildRow_col1 (s + 1) n]
    rfl

/-! ## Section 3: The Single-Defect Period-7 Control `uHat` and Pure Period-7 Control `uPer7` -/

/-- The repeating 7-bit word `0, 0, 0, 1, 0, 1, 0` of `u empty` on `1 ≤ s ≤ 152`. -/
def w7 (i : Nat) : Bool :=
  match i % 7 with
  | 3 | 5 => true
  | _ => false

/-- Pure period-7 control `uPer7 s = w7 (s + 6)`. -/
def uPer7 (s : Nat) : Bool := w7 (s + 6)

/-- Single-defect period-7 control `uHat`: preserves `uHat 0 = true` and follows `w7 (s - 1)` for `s ≥ 1`. -/
def uHat (s : Nat) : Bool :=
  if s = 0 then true else w7 (s - 1)

theorem uHat_eq_uPer7_of_pos {s : Nat} (hs : 1 ≤ s) : uHat s = uPer7 s := by
  unfold uHat uPer7 w7
  have hne : s ≠ 0 := by omega
  simp [hne, show (s - 1) % 7 = (s + 6) % 7 by omega]

theorem alt_bnot_uHat_eq_uPer7_of_ge_two {t : Nat} (ht : 2 ≤ t) :
    alt (fun s => !uHat s) t = alt (fun s => !uPer7 s) t := by
  unfold alt
  by_cases hev : t % 2 = 0
  · simp [hev]
  · simp [hev]
    exact uHat_eq_uPer7_of_pos (by omega)

/-- For all `t ≥ 2` and all depths `k`, the sideways reconstructions of `uHat` and `uPer7` are identical. -/
theorem recon_uHat_eq_uPer7_of_ge_two (k : Nat) {t : Nat} (ht : 2 ≤ t) :
    recon (alt (fun s => !uHat s)) k t = recon (alt (fun s => !uPer7 s)) k t := by
  apply recon_local k t
  intro j _
  exact alt_bnot_uHat_eq_uPer7_of_ge_two (by omega)

/-! ## Section 4: Unconditional Coalescence of the `s = 0` Defect at Depth `k ≥ 7` -/

theorem recon_uHat_eq_uPer7_t1_k3_k4 :
    recon (alt (fun s => !uHat s)) 3 1 = recon (alt (fun s => !uPer7 s)) 3 1 ∧
    recon (alt (fun s => !uHat s)) 4 1 = recon (alt (fun s => !uPer7 s)) 4 1 := by
  decide

theorem recon_uHat_eq_uPer7_t1_pair (n : Nat) :
    recon (alt (fun s => !uHat s)) (n + 3) 1 = recon (alt (fun s => !uPer7 s)) (n + 3) 1 ∧
    recon (alt (fun s => !uHat s)) (n + 4) 1 = recon (alt (fun s => !uPer7 s)) (n + 4) 1 := by
  induction n with
  | zero => exact recon_uHat_eq_uPer7_t1_k3_k4
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := recon_two (alt (fun s => !uHat s)) (n + 3) 1
    have h2 := recon_two (alt (fun s => !uPer7 s)) (n + 3) 1
    have htop := recon_uHat_eq_uPer7_of_ge_two (n + 3 + 1) (t := 2) (by omega)
    rw [show n + 1 + 4 = (n + 3) + 2 by omega, h1, h2,
      show n + 3 + 1 = n + 4 by omega] at *
    rw [htop, ih.1, ih.2]

theorem recon_uHat_eq_uPer7_t1_of_ge_three {k : Nat} (hk : 3 ≤ k) :
    recon (alt (fun s => !uHat s)) k 1 = recon (alt (fun s => !uPer7 s)) k 1 := by
  have h := (recon_uHat_eq_uPer7_t1_pair (k - 3)).1
  rwa [show k - 3 + 3 = k by omega] at h

theorem recon_uHat_eq_uPer7_t0_k7_k8 :
    recon (alt (fun s => !uHat s)) 7 0 = recon (alt (fun s => !uPer7 s)) 7 0 ∧
    recon (alt (fun s => !uHat s)) 8 0 = recon (alt (fun s => !uPer7 s)) 8 0 := by
  decide

theorem recon_uHat_eq_uPer7_t0_pair (n : Nat) :
    recon (alt (fun s => !uHat s)) (n + 7) 0 = recon (alt (fun s => !uPer7 s)) (n + 7) 0 ∧
    recon (alt (fun s => !uHat s)) (n + 8) 0 = recon (alt (fun s => !uPer7 s)) (n + 8) 0 := by
  induction n with
  | zero => exact recon_uHat_eq_uPer7_t0_k7_k8
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := recon_two (alt (fun s => !uHat s)) (n + 7) 0
    have h2 := recon_two (alt (fun s => !uPer7 s)) (n + 7) 0
    have htop := recon_uHat_eq_uPer7_t1_of_ge_three (k := n + 8) (by omega)
    rw [show n + 1 + 8 = (n + 7) + 2 by omega, h1, h2,
      show n + 7 + 1 = n + 8 by omega] at *
    rw [htop, ih.1, ih.2]

/-- **Unconditional Sideways Defect Coalescence Theorem**:
    The single initial defect at `s = 0` between `uHat` and `uPer7` is completely absorbed by depth `7`:
    for all `k ≥ 7`, `Theta (fun s => !uHat s) k = Theta (fun s => !uPer7 s) k`. -/
theorem Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven {k : Nat} (hk : 7 ≤ k) :
    Theta (fun s => !uHat s) k = Theta (fun s => !uPer7 s) k := by
  change recon (alt (fun s => !uHat s)) k 0 = recon (alt (fun s => !uPer7 s)) k 0
  have h := (recon_uHat_eq_uPer7_t0_pair (k - 7)).1
  rwa [show k - 7 + 7 = k by omega] at h

/-! ## Section 5: Single-Pass Master Certificate for Depth 599 and Control Comparison -/

/-- Compare `[col1[2*s + 1]]` against `uHat s` for `n` samples starting at `s`. -/
def checkUHatAgree : Nat → Nat → List Bool → Bool
  | _, 0, _ => true
  | s, n + 1, _ :: b :: rest => (b == uHat s) && checkUHatAgree (s + 1) n rest
  | _, _ + 1, _ => false

theorem checkUHatAgree_buildRow : ∀ (s n m : Nat),
    2 * (s + n) ≤ m →
    checkUHatAgree s n (buildRow (fun t => drv altCol empty t 1) (2 * s) (m - 2 * s)) = true →
    ∀ j, s ≤ j → j < s + n → u empty j = uHat j
  | _, 0, _, _, _, _, hj1, hj2 => by omega
  | s, n + 1, m, hm, hchk, j, hj1, hj2 => by
    rw [show m - 2 * s = (m - 2 * s - 2) + 2 by omega] at hchk
    change (drv altCol empty (2 * s + 1) 1 == uHat s) &&
        checkUHatAgree (s + 1) n (buildRow (fun t => drv altCol empty t 1) (2 * s + 2) (m - 2 * s - 2)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases hjs : j = s
    · subst hjs
      exact beq_iff_eq.mp hhead
    · rw [show 2 * s + 2 = 2 * (s + 1) by omega,
        show m - 2 * s - 2 = m - 2 * (s + 1) by omega] at htail
      exact checkUHatAgree_buildRow (s + 1) n m (by omega) htail j (by omega) (by omega)

/-- Count `true` entries in a `List Bool`. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

/-- Column `1` of `drv altCol empty` for `0 ≤ t < 600`. -/
def emptyCol1Trace600 : List Bool :=
  traceCol1 altCol 0 600 (true :: List.replicate 601 false)

theorem emptyCol1Trace600_eq_buildRow :
    emptyCol1Trace600 = buildRow (fun t => drv altCol empty t 1) 0 600 := by
  unfold emptyCol1Trace600
  have hInit : (true :: List.replicate 601 false) = buildRow (drv altCol empty 0) 0 602 := by
    rw [buildRow_drv_zero_head altCol empty 601]
    change true :: List.replicate 601 false = altCol 0 :: buildRow (fun _ => false) 1 601
    rw [buildRow_const_false 1 601]
    rfl
  rw [hInit]
  exact traceCol1_buildRow_drv altCol empty 0 600 600 (Nat.le_refl 600)

/-- Reconstructed `[Psi empty 1, ..., Psi empty 599]` from a 600-step `col1` trace. -/
def psiTraceFromCol1 (col1 : List Bool) : List Bool :=
  traceReconZero 599 (toAltNotPairs col1) (List.replicate 601 false)

theorem psiTraceFromCol1_eq_buildRow :
    psiTraceFromCol1 emptyCol1Trace600 = buildRow (Psi empty) 1 599 := by
  unfold psiTraceFromCol1
  rw [emptyCol1Trace600_eq_buildRow]
  have hCurr : toAltNotPairs (buildRow (fun t => drv altCol empty t 1) 0 600) =
      buildRow (recon (alt (fun s => !u empty s)) 1) 0 600 := by
    exact toAltNotPairs_buildRow_col1 0 300
  have hPrev : List.replicate 601 false =
      buildRow (recon (alt (fun s => !u empty s)) 0) 0 601 := by
    exact (buildRow_const_false 0 601).symm
  rw [hCurr, hPrev]
  exact traceReconZero_buildRow (alt (fun s => !u empty s)) 0 599 599 (Nat.le_refl 599)

/-- Bundle all finite evaluations on `emptyCol1Trace600` into a single pass so the kernel
    evaluates `emptyCol1Trace600` and `psiTraceFromCol1` only once. -/
def checkMilestone5Bundle (col1 : List Bool) : Bool :=
  let psi := psiTraceFromCol1 col1
  checkUHatAgree 0 153 col1 &&
  (col1.getD 307 false == false) &&
  (psi.getD 307 false == true) &&
  (psi.getD 598 false == true) &&
  (countTrue psi == 326)

theorem milestone5_bundle_cert :
    checkMilestone5Bundle emptyCol1Trace600 = true := by
  decide

/-! ## Section 6: Extracted Theorems for Support Bound `599` and Control Comparison -/

theorem u_empty_eq_uHat_upto_152 (s : Nat) (hs : s ≤ 152) :
    u empty s = uHat s := by
  have h0 := milestone5_bundle_cert
  unfold checkMilestone5Bundle at h0
  rcases Bool.and_eq_true_iff.mp h0 with ⟨h1, _⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, _⟩
  rcases Bool.and_eq_true_iff.mp h3 with ⟨hAgree, _⟩
  rw [emptyCol1Trace600_eq_buildRow] at hAgree
  exact checkUHatAgree_buildRow 0 153 600 (by omega) hAgree s (by omega) (by omega)

theorem u_empty_153_eq_false : u empty 153 = false := by
  have h0 := milestone5_bundle_cert
  unfold checkMilestone5Bundle at h0
  rcases Bool.and_eq_true_iff.mp h0 with ⟨h1, _⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, _⟩
  rcases Bool.and_eq_true_iff.mp h3 with ⟨_, h307⟩
  have hEq : emptyCol1Trace600.getD 307 false = false := beq_iff_eq.mp h307
  rw [emptyCol1Trace600_eq_buildRow, buildRow_getD (fun t => drv altCol empty t 1) 0 600 307 (by omega), Nat.zero_add] at hEq
  exact hEq

theorem uHat_153_eq_true : uHat 153 = true := rfl

theorem u_empty_153_ne_uHat_153 : u empty 153 ≠ uHat 153 := by
  rw [u_empty_153_eq_false, uHat_153_eq_true]
  decide

/-- By `Rule30ZeroBoundary.Theta_dep`, agreement of `u empty` and `uHat` on `0 ≤ s ≤ 152`
    forces `Psi empty k = Theta (fun s => !uHat s) k` for all `0 ≤ k ≤ 307`. -/
theorem Psi_empty_eq_Theta_bnot_uHat_upto_307 (k : Nat) (hk : k ≤ 307) :
    Psi empty k = Theta (fun s => !uHat s) k := by
  apply Theta_dep (fun s => !u empty s) (fun s => !uHat s) k
  intro s hs
  exact congrArg (!·) (u_empty_eq_uHat_upto_152 s (by omega))

/-- Combining `Psi_empty_eq_Theta_bnot_uHat_upto_307` with the unconditional coalescence theorem
    `Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven` shows that on `7 ≤ k ≤ 307`,
    `Psi empty k` is identical to the pure period-7 reconstruction `Theta (fun s => !uPer7 s) k`. -/
theorem Psi_empty_eq_Theta_bnot_uPer7_window_7_307 (k : Nat) (hk1 : 7 ≤ k) (hk2 : k ≤ 307) :
    Psi empty k = Theta (fun s => !uPer7 s) k := by
  rw [Psi_empty_eq_Theta_bnot_uHat_upto_307 k hk2]
  exact Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven hk1

theorem Psi_empty_308_eq_true : Psi empty 308 = true := by
  have h0 := milestone5_bundle_cert
  unfold checkMilestone5Bundle at h0
  rcases Bool.and_eq_true_iff.mp h0 with ⟨h1, _⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
  rcases Bool.and_eq_true_iff.mp h2 with ⟨_, h308⟩
  have hEq : (psiTraceFromCol1 emptyCol1Trace600).getD 307 false = true := beq_iff_eq.mp h308
  rw [psiTraceFromCol1_eq_buildRow, buildRow_getD (Psi empty) 1 599 307 (by omega)] at hEq
  exact hEq

/-- Certified evaluation of the control row `Theta (fun s => !uHat s) 308 = false` via `traceReconZero`. -/
def uHatAltTrace309 : List Bool :=
  buildRow (alt (fun s => !uHat s)) 0 309

def thetaUHatTrace308 : List Bool :=
  traceReconZero 308 uHatAltTrace309 (List.replicate 310 false)

theorem thetaUHatTrace308_eq_buildRow :
    thetaUHatTrace308 = buildRow (Theta (fun s => !uHat s)) 1 308 := by
  unfold thetaUHatTrace308 uHatAltTrace309
  have hPrev : List.replicate 310 false =
      buildRow (recon (alt (fun s => !uHat s)) 0) 0 310 := by
    exact (buildRow_const_false 0 310).symm
  rw [hPrev]
  exact traceReconZero_buildRow (alt (fun s => !uHat s)) 0 308 308 (Nat.le_refl 308)

theorem Theta_bnot_uHat_308_eq_false : Theta (fun s => !uHat s) 308 = false := by
  have hDec : thetaUHatTrace308.getD 307 false = false := by decide
  rw [thetaUHatTrace308_eq_buildRow, buildRow_getD _ 1 308 307 (by omega)] at hDec
  exact hDec

theorem Psi_empty_308_ne_Theta_bnot_uHat_308 :
    Psi empty 308 ≠ Theta (fun s => !uHat s) 308 := by
  rw [Psi_empty_308_eq_true, Theta_bnot_uHat_308_eq_false]
  decide

/-- **Certified Black Cell at Depth 599**: `Psi empty 599 = true`. -/
theorem Psi_empty_599_eq_true : Psi empty 599 = true := by
  have h0 := milestone5_bundle_cert
  unfold checkMilestone5Bundle at h0
  rcases Bool.and_eq_true_iff.mp h0 with ⟨h1, _⟩
  rcases Bool.and_eq_true_iff.mp h1 with ⟨_, h599⟩
  have hEq : (psiTraceFromCol1 emptyCol1Trace600).getD 598 false = true := beq_iff_eq.mp h599
  rw [psiTraceFromCol1_eq_buildRow, buildRow_getD (Psi empty) 1 599 598 (by omega)] at hEq
  exact hEq

/-- **Certified Black Count in `1..599`**: `[Psi empty 1, ..., Psi empty 599]` contains exactly `326` black cells. -/
theorem Psi_empty_black_count_599 :
    countTrue (buildRow (Psi empty) 1 599) = 326 := by
  have h0 := milestone5_bundle_cert
  unfold checkMilestone5Bundle at h0
  rcases Bool.and_eq_true_iff.mp h0 with ⟨_, hcnt⟩
  rw [← psiTraceFromCol1_eq_buildRow]
  exact beq_iff_eq.mp hcnt

/-- **Certified Lower Bound on Any Last Black Cell of `Psi empty`**:
    If `Psi empty` vanishes above `m`, then `599 ≤ m`. -/
theorem Psi_empty_last_black_ge_599 {m : Nat}
    (hfin : ∀ k, m < k → Psi empty k = false) :
    599 ≤ m := by
  by_cases hge : 599 ≤ m
  · exact hge
  · have h599 : Psi empty 599 = false := hfin 599 (by omega)
    rw [Psi_empty_599_eq_true] at h599
    contradiction

/-- **Certified Exclusion of Support Widths Below `599`**:
    No width `W < 599` can bound the support of `Psi empty`. -/
theorem not_Psi_empty_supported_below_599 {W : Nat} (hW : W < 599) :
    ¬ (∀ k, W < k → Psi empty k = false) := by
  intro hfin
  have hge : 599 ≤ W := Psi_empty_last_black_ge_599 hfin
  omega

#check @Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven
#check @u_empty_eq_uHat_upto_152
#check @u_empty_153_ne_uHat_153
#check @Psi_empty_eq_Theta_bnot_uHat_upto_307
#check @Psi_empty_eq_Theta_bnot_uPer7_window_7_307
#check @Psi_empty_308_ne_Theta_bnot_uHat_308
#check @Psi_empty_599_eq_true
#check @Psi_empty_black_count_599
#check @Psi_empty_last_black_ge_599
#check @not_Psi_empty_supported_below_599

#print axioms Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven
#print axioms u_empty_eq_uHat_upto_152
#print axioms u_empty_153_ne_uHat_153
#print axioms Psi_empty_eq_Theta_bnot_uHat_upto_307
#print axioms Psi_empty_eq_Theta_bnot_uPer7_window_7_307
#print axioms Psi_empty_308_ne_Theta_bnot_uHat_308
#print axioms Psi_empty_599_eq_true
#print axioms Psi_empty_black_count_599
#print axioms Psi_empty_last_black_ge_599
#print axioms not_Psi_empty_supported_below_599

end Rule30EmptyRightDefectControl599
end Ruliology.CellularAutomata
