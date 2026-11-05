import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified 728-Cycle of the Period-7 Control System (`DepthState14`)

This file certifies the exact reference dynamics of the period-7 sideways control
`aPer7 = alt (fun s => !uPer7 s)` in Lean 4 (`0 sorryAx`, `0 Classical.choice`):

1. **Temporal 14-Periodicity of `recon aPer7`**:
   - `uPer7_add_seven : ∀ s, uPer7 (s + 7) = uPer7 s`
   - `aPer7_add_fourteen : ∀ t, aPer7 (t + 14) = aPer7 t`
   - `recon_aPer7_add_fourteen : ∀ k t, recon aPer7 k (t + 14) = recon aPer7 k t`
   - `recon_aPer7_mod_fourteen : ∀ k t, recon aPer7 k t = recon aPer7 k (t % 14)`
2. **Exact 14-Bit Vector State Representation (`DepthState14`)**:
   - Represents depth `k` by the pair of 14-bit temporal slices
     `reconState14 k = (buildRow (recon aPer7 k) 0 14, buildRow (recon aPer7 (k + 1)) 0 14)`.
   - `stepDepthState14_reconState14 : ∀ k, stepDepthState14 (reconState14 k) = reconState14 (k + 1)`
   - `iterDepthState14_init : ∀ k, iterDepthState14 k initState14 = reconState14 k`
3. **Full-State Return and All-Depth Propagation (`K = 728`)**:
   - `reconState14_729_eq_1 : reconState14 729 = reconState14 1`
   - `reconState14_periodic_728 : ∀ {k}, 1 ≤ k → reconState14 (k + 728) = reconState14 k`
   - `recon_aPer7_periodic_728 : ∀ {k}, 1 ≤ k → ∀ t, recon aPer7 (k + 728) t = recon aPer7 k t`
   - `Theta_bnot_uPer7_periodic_728 : ∀ {k}, 1 ≤ k → Theta (fun s => !uPer7 s) (k + 728) = Theta (fun s => !uPer7 s) k`
   - `Theta_bnot_uHat_periodic_728 : ∀ {k}, 7 ≤ k → Theta (fun s => !uHat s) (k + 728) = Theta (fun s => !uHat s) k`
4. **Nonzero Cycle Value and Explicit Arbitrarily Deep Black Witnesses**:
   - `Theta_bnot_uPer7_seven_eq_true : Theta (fun s => !uPer7 s) 7 = true`
   - `Theta_bnot_uPer7_orbit_seven_eq_true : ∀ m, Theta (fun s => !uPer7 s) (7 + 728 * m) = true`
   - `Theta_bnot_uHat_orbit_seven_eq_true : ∀ m, Theta (fun s => !uHat s) (7 + 728 * m) = true`
5. **Minimal Scalar Period `728`**:
   - `Theta_bnot_uPer7_no_smaller_period_ge_seven`: for every `1 ≤ p < 728`,
     `¬ (∀ k, 7 ≤ k → Theta (fun s => !uPer7 s) (k + p) = Theta (fun s => !uPer7 s) k)`.
   - `Theta_bnot_uPer7_no_smaller_period_ge_one`: for every `1 ≤ p < 728`,
     `¬ (∀ k, 1 ≤ k → Theta (fun s => !uPer7 s) (k + p) = Theta (fun s => !uPer7 s) k)`.
   - `Theta_bnot_uHat_no_smaller_period_ge_seven`: for every `1 ≤ p < 728`,
     `¬ (∀ k, 7 ≤ k → Theta (fun s => !uHat s) (k + p) = Theta (fun s => !uHat s) k)`.
-/

namespace Ruliology.CellularAutomata
namespace Rule30EmptyRightPeriod7ControlCycle728

open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoCoupled
open Rule30Ether (drv drv_col0 drv_init)
open Rule30PeriodTwoSideways

set_option maxRecDepth 100000

/-! ## Section 1: The Period-7 Control `uPer7`, `uHat`, and Temporal 14-Periodicity -/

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

/-- The 14-periodic column-`-1` sequence `aPer7 = alt (fun s => !uPer7 s)`. -/
def aPer7 (t : Nat) : Bool :=
  alt (fun s => !uPer7 s) t

theorem uPer7_add_seven (s : Nat) : uPer7 (s + 7) = uPer7 s := by
  unfold uPer7 w7
  rw [show (s + 7 + 6) % 7 = (s + 6) % 7 by omega]

theorem aPer7_add_fourteen (t : Nat) : aPer7 (t + 14) = aPer7 t := by
  unfold aPer7 alt
  by_cases hev : t % 2 = 0
  · have hev14 : (t + 14) % 2 = 0 := by omega
    simp [hev, hev14]
  · have hodd14 : ¬ (t + 14) % 2 = 0 := by omega
    simp [hev, hodd14, show (t + 14) / 2 = t / 2 + 7 by omega, uPer7_add_seven]

theorem recon_aPer7_add_fourteen (k t : Nat) :
    recon aPer7 k (t + 14) = recon aPer7 k t := by
  rw [recon_shift aPer7 14 k t]
  have hshift : (fun s => aPer7 (s + 14)) = aPer7 := funext aPer7_add_fourteen
  rw [hshift]

theorem recon_aPer7_add_mul_fourteen (k t : Nat) : ∀ m : Nat,
    recon aPer7 k (t + 14 * m) = recon aPer7 k t
  | 0 => by simp
  | m + 1 => by
    rw [show t + 14 * (m + 1) = (t + 14 * m) + 14 by omega,
      recon_aPer7_add_fourteen, recon_aPer7_add_mul_fourteen k t m]

theorem recon_aPer7_mod_fourteen (k t : Nat) :
    recon aPer7 k t = recon aPer7 k (t % 14) := by
  have hdiv : t = t % 14 + 14 * (t / 14) := by omega
  conv => lhs; rw [hdiv]
  exact recon_aPer7_add_mul_fourteen k (t % 14) (t / 14)

/-! ## Section 2: Unconditional Coalescence Between `uHat` and `uPer7` (`k ≥ 7`) -/

theorem uHat_eq_uPer7_of_pos {s : Nat} (hs : 1 ≤ s) : uHat s = uPer7 s := by
  unfold uHat uPer7 w7
  have hne : s ≠ 0 := by omega
  simp [hne, show (s - 1) % 7 = (s + 6) % 7 by omega]

theorem alt_bnot_uHat_eq_aPer7_of_ge_two {t : Nat} (ht : 2 ≤ t) :
    alt (fun s => !uHat s) t = aPer7 t := by
  unfold aPer7 alt
  by_cases hev : t % 2 = 0
  · simp [hev]
  · simp [hev]
    exact uHat_eq_uPer7_of_pos (by omega)

theorem recon_uHat_eq_aPer7_of_ge_two (k : Nat) {t : Nat} (ht : 2 ≤ t) :
    recon (alt (fun s => !uHat s)) k t = recon aPer7 k t := by
  apply recon_local k t
  intro j _
  exact alt_bnot_uHat_eq_aPer7_of_ge_two (by omega)

theorem recon_uHat_eq_aPer7_t1_k3_k4 :
    recon (alt (fun s => !uHat s)) 3 1 = recon aPer7 3 1 ∧
    recon (alt (fun s => !uHat s)) 4 1 = recon aPer7 4 1 := by
  decide

theorem recon_uHat_eq_aPer7_t1_pair (n : Nat) :
    recon (alt (fun s => !uHat s)) (n + 3) 1 = recon aPer7 (n + 3) 1 ∧
    recon (alt (fun s => !uHat s)) (n + 4) 1 = recon aPer7 (n + 4) 1 := by
  induction n with
  | zero => exact recon_uHat_eq_aPer7_t1_k3_k4
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := recon_two (alt (fun s => !uHat s)) (n + 3) 1
    have h2 := recon_two aPer7 (n + 3) 1
    have htop := recon_uHat_eq_aPer7_of_ge_two (n + 3 + 1) (t := 2) (by omega)
    rw [show n + 1 + 4 = (n + 3) + 2 by omega, h1, h2,
      show n + 3 + 1 = n + 4 by omega] at *
    rw [htop, ih.1, ih.2]

theorem recon_uHat_eq_aPer7_t1_of_ge_three {k : Nat} (hk : 3 ≤ k) :
    recon (alt (fun s => !uHat s)) k 1 = recon aPer7 k 1 := by
  have h := (recon_uHat_eq_aPer7_t1_pair (k - 3)).1
  rwa [show k - 3 + 3 = k by omega] at h

theorem recon_uHat_eq_aPer7_t0_k7_k8 :
    recon (alt (fun s => !uHat s)) 7 0 = recon aPer7 7 0 ∧
    recon (alt (fun s => !uHat s)) 8 0 = recon aPer7 8 0 := by
  decide

theorem recon_uHat_eq_aPer7_t0_pair (n : Nat) :
    recon (alt (fun s => !uHat s)) (n + 7) 0 = recon aPer7 (n + 7) 0 ∧
    recon (alt (fun s => !uHat s)) (n + 8) 0 = recon aPer7 (n + 8) 0 := by
  induction n with
  | zero => exact recon_uHat_eq_aPer7_t0_k7_k8
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := recon_two (alt (fun s => !uHat s)) (n + 7) 0
    have h2 := recon_two aPer7 (n + 7) 0
    have htop := recon_uHat_eq_aPer7_t1_of_ge_three (k := n + 8) (by omega)
    rw [show n + 1 + 8 = (n + 7) + 2 by omega, h1, h2,
      show n + 7 + 1 = n + 8 by omega] at *
    rw [htop, ih.1, ih.2]

theorem Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven {k : Nat} (hk : 7 ≤ k) :
    Theta (fun s => !uHat s) k = Theta (fun s => !uPer7 s) k := by
  change recon (alt (fun s => !uHat s)) k 0 = recon aPer7 k 0
  have h := (recon_uHat_eq_aPer7_t0_pair (k - 7)).1
  rwa [show k - 7 + 7 = k by omega] at h

/-! ## Section 3: 14-Bit Vector State Representation (`DepthState14`) and `recon` Correspondence -/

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

theorem buildRow_append_singleton (f : Nat → Bool) : ∀ (p n : Nat),
    buildRow f p n ++ [f (p + n)] = buildRow f p (n + 1)
  | _, 0 => rfl
  | p, n + 1 => by
    change f p :: (buildRow f (p + 1) n ++ [f (p + (n + 1))]) =
      f p :: buildRow f (p + 1) (n + 1)
    rw [show p + (n + 1) = (p + 1) + n by omega, buildRow_append_singleton f (p + 1) n]

theorem buildRow_const_false : ∀ (p m : Nat),
    buildRow (fun _ => false) p m = List.replicate m false
  | _, 0 => rfl
  | p, m + 1 => by
    change false :: buildRow (fun _ => false) (p + 1) m = false :: List.replicate m false
    rw [buildRow_const_false (p + 1) m]

/-- One depth step of `recon` on finite slices: given `curr = recon a (k + 1)` of length `m + 1`
    and `prev = recon a k` of length `m`, compute `recon a (k + 2)` of length `m`. -/
def stepReconCol : List Bool → List Bool → List Bool
  | c0 :: c1 :: cs, p0 :: ps =>
      xor c1 (c0 || p0) :: stepReconCol (c1 :: cs) ps
  | _, _ => []

theorem stepReconCol_buildRow_exact (a : Nat → Bool) (k : Nat) : ∀ (t m : Nat),
    stepReconCol (buildRow (recon a (k + 1)) t (m + 1)) (buildRow (recon a k) t m) =
      buildRow (recon a (k + 2)) t m
  | _, 0 => rfl
  | t, m + 1 => by
    change xor (recon a (k + 1) (t + 1)) (recon a (k + 1) t || recon a k t) ::
        stepReconCol (buildRow (recon a (k + 1)) (t + 1) (m + 1)) (buildRow (recon a k) (t + 1) m) =
      recon a (k + 2) t :: buildRow (recon a (k + 2)) (t + 1) m
    rw [stepReconCol_buildRow_exact a k (t + 1) m]
    rfl

/-- A depth state of the 14-periodic sideways table consists of two consecutive 14-bit columns
    `(prev, curr)` representing `(recon aPer7 k, recon aPer7 (k + 1))` on `0 ≤ t < 14`. -/
abbrev DepthState14 := List Bool × List Bool

/-- The exact `recon` depth state at depth `k`. -/
def reconState14 (k : Nat) : DepthState14 :=
  (buildRow (recon aPer7 k) 0 14, buildRow (recon aPer7 (k + 1)) 0 14)

/-- Deterministic one-step depth evolution of a 14-periodic state `(prev, curr)`. -/
def stepDepthState14 (st : DepthState14) : DepthState14 :=
  let prev := st.1
  let curr := st.2
  let currExt := curr ++ [curr.getD 0 false]
  (curr, stepReconCol currExt prev)

/-- Iterate `stepDepthState14` `n` times. -/
def iterDepthState14 : Nat → DepthState14 → DepthState14
  | 0, st => st
  | n + 1, st => iterDepthState14 n (stepDepthState14 st)

/-- Initial depth state at `k = 0`: `(recon aPer7 0, recon aPer7 1)` on `0 ≤ t < 14`. -/
def initState14 : DepthState14 :=
  (List.replicate 14 false, buildRow aPer7 0 14)

theorem initState14_eq_reconState14_zero :
    initState14 = reconState14 0 := by
  unfold initState14 reconState14
  rw [← buildRow_const_false 0 14]
  rfl

/-- **1. Vector Update Agrees with `recon`**:
    One application of `stepDepthState14` advances `reconState14 k` to `reconState14 (k + 1)`. -/
theorem stepDepthState14_reconState14 (k : Nat) :
    stepDepthState14 (reconState14 k) = reconState14 (k + 1) := by
  unfold stepDepthState14 reconState14
  dsimp
  have hHead : (buildRow (recon aPer7 (k + 1)) 0 14).getD 0 false =
      recon aPer7 (k + 1) (0 + 14) := by
    rw [buildRow_getD_zero (recon aPer7 (k + 1)) 0 13, Nat.zero_add,
      recon_aPer7_add_fourteen (k + 1) 0]
  rw [hHead, buildRow_append_singleton (recon aPer7 (k + 1)) 0 14,
    stepReconCol_buildRow_exact aPer7 k 0 14]

theorem iterDepthState14_reconState14 : ∀ (n k : Nat),
    iterDepthState14 n (reconState14 k) = reconState14 (k + n)
  | 0, k => by simp [iterDepthState14]
  | n + 1, k => by
    unfold iterDepthState14
    rw [stepDepthState14_reconState14 k, iterDepthState14_reconState14 n (k + 1),
      show k + 1 + n = k + (n + 1) by omega]

theorem iterDepthState14_init (k : Nat) :
    iterDepthState14 k initState14 = reconState14 k := by
  rw [initState14_eq_reconState14_zero, iterDepthState14_reconState14 k 0, Nat.zero_add]

/-! ## Section 4: Certified Full-State Return at `K = 728` and All-Depth Propagation -/

theorem iterDepthState14_729_eq_1 :
    iterDepthState14 729 initState14 = iterDepthState14 1 initState14 := by
  decide

/-- **2. Exact Full-State Return**:
    The 28-bit state `(recon aPer7 k, recon aPer7 (k + 1))` at `k = 729` equals the state at `k = 1`. -/
theorem reconState14_729_eq_1 :
    reconState14 729 = reconState14 1 := by
  rw [← iterDepthState14_init 729, ← iterDepthState14_init 1]
  exact iterDepthState14_729_eq_1

/-- **3. Deterministic Propagation to Every Later Depth (`k ≥ 1`)**:
    For every `k ≥ 1`, `reconState14 (k + 728) = reconState14 k`. -/
theorem reconState14_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    reconState14 (k + 728) = reconState14 k := by
  rw [show k + 728 = 729 + (k - 1) by omega,
    ← iterDepthState14_reconState14 (k - 1) 729,
    reconState14_729_eq_1,
    iterDepthState14_reconState14 (k - 1) 1,
    show 1 + (k - 1) = k by omega]

theorem buildRow_recon_aPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    buildRow (recon aPer7 (k + 728)) 0 14 = buildRow (recon aPer7 k) 0 14 :=
  congrArg Prod.fst (reconState14_periodic_728 hk)

/-- Full 2D periodicity of `recon aPer7`: for every `k ≥ 1` and every `t ≥ 0`,
    `recon aPer7 (k + 728) t = recon aPer7 k t`. -/
theorem recon_aPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) (t : Nat) :
    recon aPer7 (k + 728) t = recon aPer7 k t := by
  rw [recon_aPer7_mod_fourteen (k + 728) t, recon_aPer7_mod_fourteen k t]
  have hlt : t % 14 < 14 := by omega
  have h1 := buildRow_getD (recon aPer7 (k + 728)) 0 14 (t % 14) hlt
  have h2 := buildRow_getD (recon aPer7 k) 0 14 (t % 14) hlt
  rw [Nat.zero_add] at h1 h2
  rw [← h1, ← h2, buildRow_recon_aPer7_periodic_728 hk]

/-- Scalar spatial period `728` of `Theta (fun s => !uPer7 s)` for all `k ≥ 1`. -/
theorem Theta_bnot_uPer7_periodic_728 {k : Nat} (hk : 1 ≤ k) :
    Theta (fun s => !uPer7 s) (k + 728) = Theta (fun s => !uPer7 s) k :=
  recon_aPer7_periodic_728 hk 0

theorem Theta_bnot_uPer7_add_mul_728 {k : Nat} (hk : 1 ≤ k) : ∀ m : Nat,
    Theta (fun s => !uPer7 s) (k + 728 * m) = Theta (fun s => !uPer7 s) k
  | 0 => by simp
  | m + 1 => by
    rw [show k + 728 * (m + 1) = (k + 728 * m) + 728 by omega,
      Theta_bnot_uPer7_periodic_728 (by omega),
      Theta_bnot_uPer7_add_mul_728 hk m]

/-- Scalar spatial period `728` of the single-defect control `Theta (fun s => !uHat s)` for all `k ≥ 7`. -/
theorem Theta_bnot_uHat_periodic_728 {k : Nat} (hk : 7 ≤ k) :
    Theta (fun s => !uHat s) (k + 728) = Theta (fun s => !uHat s) k := by
  rw [Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven (by omega),
    Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven hk,
    Theta_bnot_uPer7_periodic_728 (by omega)]

/-! ## Section 5: Nonzero Cycle Value and Arbitrarily Deep Black Witnesses -/

/-- **4. Nonzero Value on the Cycle**: `Theta (fun s => !uPer7 s) 7 = true`. -/
theorem Theta_bnot_uPer7_seven_eq_true :
    Theta (fun s => !uPer7 s) 7 = true := by
  decide

theorem Theta_bnot_uPer7_orbit_seven_eq_true (m : Nat) :
    Theta (fun s => !uPer7 s) (7 + 728 * m) = true := by
  rw [Theta_bnot_uPer7_add_mul_728 (by omega) m]
  exact Theta_bnot_uPer7_seven_eq_true

theorem Theta_bnot_uHat_orbit_seven_eq_true (m : Nat) :
    Theta (fun s => !uHat s) (7 + 728 * m) = true := by
  rw [Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven (by omega)]
  exact Theta_bnot_uPer7_orbit_seven_eq_true m

/-- Explicit unbounded black-cell witness for `Theta (fun s => !uPer7 s)`:
    for every `W`, depth `d = 7 + 728 * (W + 1) > W` is black. -/
theorem exists_gt_Theta_bnot_uPer7_eq_true (W : Nat) :
    ∃ d : Nat, W < d ∧ Theta (fun s => !uPer7 s) d = true :=
  ⟨7 + 728 * (W + 1), by omega, Theta_bnot_uPer7_orbit_seven_eq_true (W + 1)⟩

/-- Explicit unbounded black-cell witness for `Theta (fun s => !uHat s)`:
    for every `W`, depth `d = 7 + 728 * (W + 1) > W` is black. -/
theorem exists_gt_Theta_bnot_uHat_eq_true (W : Nat) :
    ∃ d : Nat, W < d ∧ Theta (fun s => !uHat s) d = true :=
  ⟨7 + 728 * (W + 1), by omega, Theta_bnot_uHat_orbit_seven_eq_true (W + 1)⟩

/-! ## Section 6: Minimal Scalar Period `728` -/

/-- Record `[Theta (fun s => !uPer7 s) k, ..., Theta (fun s => !uPer7 s) (k + n - 1)]`
    by stepping `DepthState14` `n` times in `O(14 * n)` operations. -/
def traceThetaPer7 : Nat → DepthState14 → List Bool
  | 0, _ => []
  | n + 1, st => st.1.getD 0 false :: traceThetaPer7 n (stepDepthState14 st)

theorem traceThetaPer7_reconState14 : ∀ (n k : Nat),
    traceThetaPer7 n (reconState14 k) = buildRow (Theta (fun s => !uPer7 s)) k n
  | 0, _ => rfl
  | n + 1, k => by
    unfold traceThetaPer7
    change (buildRow (recon aPer7 k) 0 14).getD 0 false ::
        traceThetaPer7 n (stepDepthState14 (reconState14 k)) =
      Theta (fun s => !uPer7 s) k :: buildRow (Theta (fun s => !uPer7 s)) (k + 1) n
    rw [buildRow_getD_zero (recon aPer7 k) 0 13,
      stepDepthState14_reconState14 k,
      traceThetaPer7_reconState14 n (k + 1)]
    rfl

/-- Compare `xs` and `ys` over `n` entries; return `true` as soon as a mismatch `a != b` is found. -/
def hasMismatchWithin : Nat → List Bool → List Bool → Bool
  | 0, _, _ => false
  | n + 1, a :: xs, b :: ys => (a != b) || hasMismatchWithin n xs ys
  | _ + 1, _, _ => false

theorem hasMismatchWithin_buildRow (f : Nat → Bool) : ∀ (n k1 k2 : Nat),
    hasMismatchWithin n (buildRow f k1 n) (buildRow f k2 n) = true →
    ∃ j : Nat, j < n ∧ f (k1 + j) ≠ f (k2 + j)
  | 0, _, _, h => by contradiction
  | n + 1, k1, k2, h => by
    change (f k1 != f k2) ||
        hasMismatchWithin n (buildRow f (k1 + 1) n) (buildRow f (k2 + 1) n) = true at h
    rcases Bool.or_eq_true_iff.mp h with hhead | htail
    · refine ⟨0, by omega, ?_⟩
      simpa using bne_iff_ne.mp hhead
    · obtain ⟨j, hj, hne⟩ := hasMismatchWithin_buildRow f n (k1 + 1) (k2 + 1) htail
      refine ⟨j + 1, by omega, ?_⟩
      rwa [show k1 + (j + 1) = k1 + 1 + j by omega,
        show k2 + (j + 1) = k2 + 1 + j by omega]

/-- Check that for each of the next `cnt` shifts, `shiftedRest` has a mismatch with `base` within `728` entries. -/
def allShiftsHaveMismatch : Nat → List Bool → List Bool → Bool
  | 0, _, _ => true
  | cnt + 1, base, _ :: shiftedRest =>
      hasMismatchWithin 728 base shiftedRest &&
      allShiftsHaveMismatch cnt base shiftedRest
  | _ + 1, _, [] => false

theorem hasMismatchWithin_trunc (f : Nat → Bool) : ∀ (n k1 k2 r : Nat),
    n ≤ r →
    hasMismatchWithin n (buildRow f k1 n) (buildRow f k2 r) =
      hasMismatchWithin n (buildRow f k1 n) (buildRow f k2 n)
  | 0, _, _, _, _ => rfl
  | n + 1, k1, k2, r, hr => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    change ((f k1 != f k2) || hasMismatchWithin n (buildRow f (k1 + 1) n) (buildRow f (k2 + 1) r')) =
      ((f k1 != f k2) || hasMismatchWithin n (buildRow f (k1 + 1) n) (buildRow f (k2 + 1) n))
    rw [hasMismatchWithin_trunc f n (k1 + 1) (k2 + 1) r' (by omega)]

theorem allShiftsHaveMismatch_buildRow (f : Nat → Bool) : ∀ (cnt k2 m : Nat),
    cnt + 728 ≤ m →
    allShiftsHaveMismatch cnt (buildRow f 7 728) (buildRow f k2 (m + 1)) = true →
    ∀ d : Nat, d < cnt → ∃ j : Nat, j < 728 ∧ f (7 + j) ≠ f (k2 + 1 + d + j)
  | 0, _, _, _, _, _, hd => by omega
  | cnt + 1, k2, m, hm, hchk, d, hd => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    change (hasMismatchWithin 728 (buildRow f 7 728) (buildRow f (k2 + 1) (m' + 1)) &&
        allShiftsHaveMismatch cnt (buildRow f 7 728) (buildRow f (k2 + 1) (m' + 1))) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    cases d with
    | zero =>
      rw [hasMismatchWithin_trunc f 728 7 (k2 + 1) (m' + 1) (by omega)] at hhead
      obtain ⟨j, hj, hne⟩ := hasMismatchWithin_buildRow f 728 7 (k2 + 1) hhead
      refine ⟨j, hj, ?_⟩
      rwa [show k2 + 1 + 0 + j = k2 + 1 + j by omega]
    | succ d' =>
      obtain ⟨j, hj, hne⟩ := allShiftsHaveMismatch_buildRow f cnt (k2 + 1) m' (by omega) htail d' (by omega)
      refine ⟨j, hj, ?_⟩
      rwa [show k2 + 1 + (d' + 1) + j = (k2 + 1) + 1 + d' + j by omega]

/-- Single-pass trace of `Theta (fun s => !uPer7 s)` for `7 ≤ k < 7 + 1456`. -/
def thetaPer7TraceFrom7 : List Bool :=
  traceThetaPer7 1456 (iterDepthState14 7 initState14)

theorem thetaPer7TraceFrom7_eq_buildRow :
    thetaPer7TraceFrom7 = buildRow (Theta (fun s => !uPer7 s)) 7 1456 := by
  unfold thetaPer7TraceFrom7
  rw [iterDepthState14_init 7]
  exact traceThetaPer7_reconState14 1456 7

def checkMinimalPeriod728 (xs : List Bool) : Bool :=
  allShiftsHaveMismatch 727 (xs.take 728) xs

theorem minimal_period_728_cert :
    checkMinimalPeriod728 thetaPer7TraceFrom7 = true := by
  decide

theorem take_buildRow (f : Nat → Bool) : ∀ (n m k : Nat),
    n ≤ m → (buildRow f k m).take n = buildRow f k n
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | n + 1, m + 1, k, h => by
    change f k :: (buildRow f (k + 1) m).take n = f k :: buildRow f (k + 1) n
    rw [take_buildRow f n m (k + 1) (by omega)]

/-- **5. Minimal Scalar Period `728` on `k ≥ 7` (`Theta (fun s => !uPer7 s)`)**:
    No positive period `p < 728` holds for `Theta (fun s => !uPer7 s)` on `k ≥ 7`. -/
theorem Theta_bnot_uPer7_no_smaller_period_ge_seven {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 728) :
    ¬ (∀ k : Nat, 7 ≤ k → Theta (fun s => !uPer7 s) (k + p) = Theta (fun s => !uPer7 s) k) := by
  intro hper
  have hcert := minimal_period_728_cert
  unfold checkMinimalPeriod728 at hcert
  rw [thetaPer7TraceFrom7_eq_buildRow, take_buildRow _ 728 1456 7 (by omega)] at hcert
  obtain ⟨j, _, hne⟩ :=
    allShiftsHaveMismatch_buildRow (Theta (fun s => !uPer7 s)) 727 7 1455 (by omega) hcert (p - 1) (by omega)
  apply hne
  rw [show 7 + 1 + (p - 1) + j = (7 + j) + p by omega]
  exact (hper (7 + j) (by omega)).symm

/-- **Minimal Scalar Period `728` on `k ≥ 1` (`Theta (fun s => !uPer7 s)`)**:
    No positive period `p < 728` holds for `Theta (fun s => !uPer7 s)` on `k ≥ 1`. -/
theorem Theta_bnot_uPer7_no_smaller_period_ge_one {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 728) :
    ¬ (∀ k : Nat, 1 ≤ k → Theta (fun s => !uPer7 s) (k + p) = Theta (fun s => !uPer7 s) k) := by
  intro hper
  exact Theta_bnot_uPer7_no_smaller_period_ge_seven hp1 hp2 (fun k hk => hper k (by omega))

/-- **Minimal Scalar Period `728` on `k ≥ 7` (`Theta (fun s => !uHat s)`)**:
    No positive period `p < 728` holds for `Theta (fun s => !uHat s)` on `k ≥ 7`. -/
theorem Theta_bnot_uHat_no_smaller_period_ge_seven {p : Nat} (hp1 : 1 ≤ p) (hp2 : p < 728) :
    ¬ (∀ k : Nat, 7 ≤ k → Theta (fun s => !uHat s) (k + p) = Theta (fun s => !uHat s) k) := by
  intro hper
  apply Theta_bnot_uPer7_no_smaller_period_ge_seven hp1 hp2
  intro k hk
  rw [← Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven (by omega),
    ← Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven hk]
  exact hper k hk

#check @stepDepthState14_reconState14
#check @iterDepthState14_init
#check @reconState14_729_eq_1
#check @reconState14_periodic_728
#check @recon_aPer7_periodic_728
#check @Theta_bnot_uPer7_periodic_728
#check @Theta_bnot_uHat_periodic_728
#check @Theta_bnot_uPer7_orbit_seven_eq_true
#check @Theta_bnot_uHat_orbit_seven_eq_true
#check @exists_gt_Theta_bnot_uPer7_eq_true
#check @exists_gt_Theta_bnot_uHat_eq_true
#check @Theta_bnot_uPer7_no_smaller_period_ge_seven
#check @Theta_bnot_uPer7_no_smaller_period_ge_one
#check @Theta_bnot_uHat_no_smaller_period_ge_seven

#print axioms stepDepthState14_reconState14
#print axioms iterDepthState14_init
#print axioms reconState14_729_eq_1
#print axioms reconState14_periodic_728
#print axioms recon_aPer7_periodic_728
#print axioms Theta_bnot_uPer7_periodic_728
#print axioms Theta_bnot_uHat_periodic_728
#print axioms Theta_bnot_uPer7_orbit_seven_eq_true
#print axioms Theta_bnot_uHat_orbit_seven_eq_true
#print axioms exists_gt_Theta_bnot_uPer7_eq_true
#print axioms exists_gt_Theta_bnot_uHat_eq_true
#print axioms Theta_bnot_uPer7_no_smaller_period_ge_seven
#print axioms Theta_bnot_uPer7_no_smaller_period_ge_one
#print axioms Theta_bnot_uHat_no_smaller_period_ge_seven

end Rule30EmptyRightPeriod7ControlCycle728
end Ruliology.CellularAutomata
