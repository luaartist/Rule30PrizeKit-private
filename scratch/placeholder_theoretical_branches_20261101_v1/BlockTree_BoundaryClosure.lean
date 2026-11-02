import CorePredicates
import GeneralPeriod_Routes

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-!
# Exact Block-to-Block Tree Dynamics, Boundary Closure, & Decreasing-Rank Certificates

GREP TAG PREFIX: `BLOCK_TREE_CLOSURE::`

This module directly answers the foundational block-dynamics question for Rule 30 (`Problem1`):

> **Question**: *Define one block object, including its boundary information. Derive its exact
> successor relation. Then determine whether those successors admit a reusable, universally valid
> certificate rule—or whether new information must be added at every level.*
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Exact Block Object with Explicit Boundary Inputs (`BoundaryAugmentedBlock`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Fundamental Rule 30 algebraic sensitivity identities (`0 sorry`):
    1. Left-permutivity: negating the left bit `p` always negates `r30 p q r`.
    2. Right `1`-shielding: when the center bit `q = true`, `r30 p true r` is independent of `r`.
    3. Right unshielded sensitivity: when `q = false`, negating `r` negates `r30 p false r`. -/
theorem r30_not_left (p q r : Bool) :
    r30 (!p) q r = !(r30 p q r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem r30_true_mid (p r1 r2 : Bool) :
    r30 p true r1 = r30 p true r2 := by
  cases p <;> rfl

theorem r30_false_mid_not_right (p r : Bool) :
    r30 p false (!r) = !(r30 p false r) := by
  cases p <;> cases r <;> rfl

/-- An internal block of `W` contiguous Rule 30 cells `(b_0, b_1, ..., b_{W-1})`. -/
abbrev Rule30Block (W : Nat) := Fin W → Bool

/-- A global spatial row configuration `Int → Bool` and its one-step global Rule 30 evolution. -/
abbrev SpatialRow := Int → Bool

def globalRule30Step (row : SpatialRow) (x : Int) : Bool :=
  r30 (row (x - 1)) (row x) (row (x + 1))

/-- Concrete width-3 block constructor `(b0, b1, b2)` for explicit finite-block theorems. -/
def mkBlock3 (b0 b1 b2 : Bool) : Rule30Block 3
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨_ + 2, _⟩ => b2

/-- **Block Object Including Boundary Information (`BoundaryAugmentedBlock W`)**:
    Captures a contiguous block of `W` internal cells together with the two immediate exterior
    boundary cells `leftBoundary` ($b_{-1}$) and `rightBoundary` ($b_W$) required to determine the
    exact width-`W` successor block at the next time step. -/
structure BoundaryAugmentedBlock (W : Nat) where
  leftBoundary  : Bool
  interior      : Rule30Block W
  rightBoundary : Bool

/-- Extended `(W + 2)`-cell lookup for a `BoundaryAugmentedBlock W` indexed by `k : Nat`:
    - `k = 0` returns `leftBoundary`,
    - `k = i + 1` with `i < W` returns `interior ⟨i, h⟩`,
    - `k = i + 1` with `i ≥ W` returns `rightBoundary`. -/
def BoundaryAugmentedBlock.cellAt {W : Nat} (B : BoundaryAugmentedBlock W) : Nat → Bool
  | 0 => B.leftBoundary
  | i + 1 =>
      if h : i < W then
        B.interior ⟨i, h⟩
      else
        B.rightBoundary

/-- **Exact One-Step Block Successor Relation (`stepBoundaryBlock`)**:
    Maps a `BoundaryAugmentedBlock W` at time `t` to its exact width-`W` internal successor
    block `Rule30Block W` at time `t + 1`. -/
def stepBoundaryBlock {W : Nat} (B : BoundaryAugmentedBlock W) : Rule30Block W :=
  fun i =>
    r30 (B.cellAt i.1) (B.cellAt (i.1 + 1)) (B.cellAt (i.1 + 2))

/-- Extracts a `BoundaryAugmentedBlock W` from a global spatial configuration `row : SpatialRow`
    anchored at spatial offset `x0 : Int`. -/
def extractBoundaryBlock (W : Nat) (row : SpatialRow) (x0 : Int) : BoundaryAugmentedBlock W where
  leftBoundary  := row (x0 - 1)
  interior      := fun i => row (x0 + (i.1 : Int))
  rightBoundary := row (x0 + (W : Int))

/-- **Exact Local-to-Global Soundness Theorem (`0 sorry`)**:
    For every global configuration `row : SpatialRow`, spatial offset `x0 : Int`, width `W : Nat`,
    and internal cell `i : Fin W`, the block successor `stepBoundaryBlock (extractBoundaryBlock W row x0) i`
    is identically equal to the global Rule 30 step `globalRule30Step row (x0 + i)`. -/
theorem stepBoundaryBlock_matches_global (W : Nat) (row : SpatialRow) (x0 : Int) (i : Fin W) :
    stepBoundaryBlock (extractBoundaryBlock W row x0) i = globalRule30Step row (x0 + (i.1 : Int)) := by
  unfold stepBoundaryBlock globalRule30Step
  have hMid :
      (extractBoundaryBlock W row x0).cellAt (i.1 + 1) = row (x0 + (i.1 : Int)) := by
    dsimp [BoundaryAugmentedBlock.cellAt, extractBoundaryBlock]
    simp [i.2]
  have hLeft :
      (extractBoundaryBlock W row x0).cellAt i.1 = row (x0 + (i.1 : Int) - 1) := by
    rcases hx : i.1 with _ | j
    · dsimp [BoundaryAugmentedBlock.cellAt, extractBoundaryBlock]
      have hEq : x0 + (0 : Int) - 1 = x0 - 1 := by omega
      rw [hEq]
    · dsimp [BoundaryAugmentedBlock.cellAt, extractBoundaryBlock]
      have hj : j < W := by omega
      simp [hj]
      have hEq : x0 + (j : Int) = x0 + ((j : Int) + 1) - 1 := by omega
      rw [hEq]
  have hRight :
      (extractBoundaryBlock W row x0).cellAt (i.1 + 2) = row (x0 + (i.1 : Int) + 1) := by
    dsimp [BoundaryAugmentedBlock.cellAt, extractBoundaryBlock]
    by_cases hlt : i.1 + 1 < W
    · simp [hlt]
      have hEq : x0 + ((i.1 : Int) + 1) = x0 + (i.1 : Int) + 1 := by omega
      rw [hEq]
    · simp [hlt]
      have hW : i.1 + 1 = W := by omega
      have hEq : x0 + (W : Int) = x0 + (i.1 : Int) + 1 := by omega
      rw [hEq]
  rw [hLeft, hMid, hRight]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Formal Proof of the Wolfram 5-Cell Boundary Counterexample (`00000` vs `10000`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Five-cell state `0 0 0 0 0`: central 3-cell block `0 0 0` with `leftBoundary = 0`, `rightBoundary = 0`. -/
def wolframFiveCells_00000 : BoundaryAugmentedBlock 3 where
  leftBoundary  := false
  interior      := mkBlock3 false false false
  rightBoundary := false

/-- Five-cell state `1 0 0 0 0`: central 3-cell block `0 0 0` with `leftBoundary = 1`, `rightBoundary = 0`. -/
def wolframFiveCells_10000 : BoundaryAugmentedBlock 3 where
  leftBoundary  := true
  interior      := mkBlock3 false false false
  rightBoundary := false

/-- **Wolfram 5-Cell Example 1 (`0 sorry`)**:
    Five cells `0 0 0 0 0` (central block `0 0 0`) evolve to next central block `0 0 0`. -/
theorem wolfram_five_cell_example_00000 :
    stepBoundaryBlock wolframFiveCells_00000 ⟨0, by decide⟩ = false ∧
    stepBoundaryBlock wolframFiveCells_00000 ⟨1, by decide⟩ = false ∧
    stepBoundaryBlock wolframFiveCells_00000 ⟨2, by decide⟩ = false := by
  decide

/-- **Wolfram 5-Cell Example 2 (`0 sorry`)**:
    Five cells `1 0 0 0 0` (same central block `0 0 0`, left boundary `1`) evolve to next
    central block `1 0 0`. -/
theorem wolfram_five_cell_example_10000 :
    stepBoundaryBlock wolframFiveCells_10000 ⟨0, by decide⟩ = true ∧
    stepBoundaryBlock wolframFiveCells_10000 ⟨1, by decide⟩ = false ∧
    stepBoundaryBlock wolframFiveCells_10000 ⟨2, by decide⟩ = false := by
  decide

/-- **Boundary Necessity Theorem (`0 sorry`)**:
    Two `BoundaryAugmentedBlock 3` states with the **exact same internal block** (`0 0 0`) produce
    different successor blocks (`0 0 0` vs `1 0 0`). Consequently, no deterministic evolution rule
    `F : Rule30Block 3 → Rule30Block 3` can exist on unaugmented internal blocks alone. -/
theorem internal_block_alone_not_closed :
    wolframFiveCells_00000.interior = wolframFiveCells_10000.interior ∧
    stepBoundaryBlock wolframFiveCells_00000 ⟨0, by decide⟩ ≠
      stepBoundaryBlock wolframFiveCells_10000 ⟨0, by decide⟩ ∧
    ¬ ∃ F : Rule30Block 3 → Rule30Block 3,
        F wolframFiveCells_00000.interior = stepBoundaryBlock wolframFiveCells_00000 ∧
        F wolframFiveCells_10000.interior = stepBoundaryBlock wolframFiveCells_10000 := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨F, h0, h1⟩
  have hEq : stepBoundaryBlock wolframFiveCells_00000 = stepBoundaryBlock wolframFiveCells_10000 := by
    rw [← h0, ← h1]
    rfl
  have hCell := congrFun hEq ⟨0, by decide⟩
  revert hCell
  decide

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §3. Exact Boundary-Closure vs. New-Information Dichotomy Theorems (`0 sorry`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Left-Boundary Sensitivity Theorem (`0 sorry`)**:
    For ANY internal block `interior : Rule30Block (W + 1)` and ANY `rightBoundary : Bool`,
    flipping `leftBoundary` **always** flips the leftmost successor cell `⟨0, _⟩`.
    Therefore, **1 bit of left-boundary information is ALWAYS required at every tree level**
    unless fixed by an external invariant. -/
theorem stepBoundaryBlock_left_always_open {W : Nat}
    (L R : Bool) (interior : Rule30Block (W + 1)) :
    stepBoundaryBlock ⟨!L, interior, R⟩ ⟨0, Nat.succ_pos W⟩ =
      !(stepBoundaryBlock ⟨L, interior, R⟩ ⟨0, Nat.succ_pos W⟩) := by
  unfold stepBoundaryBlock BoundaryAugmentedBlock.cellAt
  dsimp
  by_cases h1 : 1 < W + 1
  · simp [h1, r30_not_left]
  · simp [h1, r30_not_left]

/-- **Right-Boundary `1`-Shielding Closure Theorem (`0 sorry`)**:
    For any block of width `W + 2`, if the rightmost internal cell is `true`
    (`interior ⟨W + 1, _⟩ = true`), then the rightmost successor cell `⟨W + 1, _⟩` (and hence the
    **entire** successor block) is **100% independent of `rightBoundary`**!
    In this case, **zero new right-boundary information is needed at this tree level**. -/
theorem stepBoundaryBlock_right_closed_of_last_true {W : Nat}
    (L R1 R2 : Bool) (interior : Rule30Block (W + 2))
    (hShield : interior ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ = true) :
    stepBoundaryBlock ⟨L, interior, R1⟩ ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ =
      stepBoundaryBlock ⟨L, interior, R2⟩ ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ := by
  unfold stepBoundaryBlock BoundaryAugmentedBlock.cellAt
  dsimp
  have hW : W < W + 2 := by omega
  have hW1 : W + 1 < W + 2 := Nat.lt_succ_self (W + 1)
  have hNotW2 : ¬ (W + 1 + 1 < W + 2) := by omega
  simp [hW, hW1, hNotW2, hShield]
  exact r30_true_mid _ R1 R2

/-- **Right-Boundary Openness Theorem when Unshielded (`0 sorry`)**:
    For any block of width `W + 2`, if the rightmost internal cell is `false`
    (`interior ⟨W + 1, _⟩ = false`), then flipping `rightBoundary` **always** flips the
    rightmost successor cell `⟨W + 1, _⟩`.
    In this case, **1 bit of new right-boundary information MUST be supplied at this tree level**. -/
theorem stepBoundaryBlock_right_open_of_last_false {W : Nat}
    (L R : Bool) (interior : Rule30Block (W + 2))
    (hUnshield : interior ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ = false) :
    stepBoundaryBlock ⟨L, interior, !R⟩ ⟨W + 1, Nat.lt_succ_self (W + 1)⟩ =
      !(stepBoundaryBlock ⟨L, interior, R⟩ ⟨W + 1, Nat.lt_succ_self (W + 1)⟩) := by
  unfold stepBoundaryBlock BoundaryAugmentedBlock.cellAt
  dsimp
  have hW : W < W + 2 := by omega
  have hW1 : W + 1 < W + 2 := Nat.lt_succ_self (W + 1)
  have hNotW2 : ¬ (W + 1 + 1 < W + 2) := by omega
  simp [hW, hW1, hNotW2, hUnshield, r30_false_mid_not_right]

/-- **Shrunk Interior Block (`shrunkInteriorBlock`)**:
    An unaugmented block of width `W + 2` deterministically computes its interior `W` cells
    (`i + 1` for `i : Fin W`) with **zero boundary inputs**. -/
def shrunkInteriorBlock {W : Nat} (interior : Rule30Block (W + 2)) : Rule30Block W :=
  fun i =>
    r30
      (interior ⟨i.1, by omega⟩)
      (interior ⟨i.1 + 1, by omega⟩)
      (interior ⟨i.1 + 2, by omega⟩)

/-- **Shrunk Interior Complete Closure Theorem (`0 sorry`)**:
    For every interior cell `i : Fin W` of a `(W + 2)`-wide block, `stepBoundaryBlock` is
    100% independent of both `leftBoundary` and `rightBoundary` and equals `shrunkInteriorBlock`. -/
theorem shrunkInterior_completely_closed {W : Nat}
    (L R : Bool) (interior : Rule30Block (W + 2)) (i : Fin W) :
    stepBoundaryBlock ⟨L, interior, R⟩ ⟨i.1 + 1, by omega⟩ =
      shrunkInteriorBlock interior i := by
  unfold stepBoundaryBlock shrunkInteriorBlock BoundaryAugmentedBlock.cellAt
  dsimp
  have h0 : i.1 < W + 2 := by omega
  have h1 : i.1 + 1 < W + 2 := by omega
  have h2 : i.1 + 2 < W + 2 := by omega
  simp [h0, h1, h2]

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §4. Well-Founded Block-Tree Decreasing-Rank Certificate Architecture (`0 sorry`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- **Symbolic Block-Tree Descent Certificate (`BlockTreeDescentCertificate`)**:
    Formalizes the 6-step finite-to-infinite proof architecture highlighted by Perplexity:
    1. A symbolic block/tree state type `State` representing surviving periodic candidates,
    2. An admissibility predicate `Admissible : State → Prop`,
    3. A deterministic transition `nextState : State → State` that preserves admissibility,
    4. Coverage: any eventually periodic center-column witness `(T, P)` induces an initial
       admissible state `initState T P`,
    5. A natural-number rank `rank : State → Nat` that **strictly decreases** on every
       admissible transition (`rank (nextState s) < rank s`), discharging impossibility by
       infinite descent in `Nat`! -/
structure BlockTreeDescentCertificate where
  State : Type
  Admissible : State → Prop
  nextState : State → State
  rank : State → Nat
  initState : (T P : Nat) → 0 < P → (∀ t, T ≤ t → center (t + P) = center t) → State
  init_admissible :
    ∀ T P (hP : 0 < P) (hPer : ∀ t, T ≤ t → center (t + P) = center t),
      Admissible (initState T P hP hPer)
  step_preserves_admissible :
    ∀ s, Admissible s → Admissible (nextState s)
  step_strictly_decreases_rank :
    ∀ s, Admissible s → rank (nextState s) < rank s

/-- Bounded rank-descent eliminator proved by structural recursion on `n : Nat`. -/
theorem no_admissible_state_below_rank
    (cert : BlockTreeDescentCertificate) :
    ∀ (n : Nat) (st : cert.State), cert.rank st ≤ n → ¬ cert.Admissible st
  | 0, st, hLe, hAdm => by
      have hLt := cert.step_strictly_decreases_rank st hAdm
      omega
  | n + 1, st, hLe, hAdm => by
      have hNextAdm := cert.step_preserves_admissible st hAdm
      have hNextLt := cert.step_strictly_decreases_rank st hAdm
      have hNextLe : cert.rank (cert.nextState st) ≤ n := by omega
      exact no_admissible_state_below_rank cert n (cert.nextState st) hNextLe hNextAdm

/-- **No Admissible State Can Survive Forever Under Strictly Decreasing Rank (`0 sorry`)**:
    No state `s` can satisfy `Admissible s` under a transition that preserves `Admissible` and
    strictly decreases `rank : State → Nat`. -/
theorem no_admissible_state_of_strict_rank_descent
    (cert : BlockTreeDescentCertificate) (s : cert.State) :
    ¬ cert.Admissible s :=
  no_admissible_state_below_rank cert (cert.rank s) s (Nat.le_refl _)

/-- **Universal Block-Tree Soundness Theorem (`0 sorry`)**:
    Any valid `BlockTreeDescentCertificate` immediately proves `Rule30Prize.Problem1` in the
    Lean 4 kernel. -/
theorem problem1_of_block_tree_decreasing_rank
    (cert : BlockTreeDescentCertificate) :
    Problem1 := by
  rintro ⟨T, P, hP, hPer⟩
  have hAdm := cert.init_admissible T P hP hPer
  exact no_admissible_state_of_strict_rank_descent cert (cert.initState T P hP hPer) hAdm

/-- **Resolution of the Carrier Normalization Rank Question (`0 sorry`)**:
    Explains why raw `Δ` cannot be used directly as the decreasing rank for `stepTwoShiftedCarrier`
    (`Δ ↦ Δ + 2` increases `Δ`), whereas for any finite exclusion horizon `M`, the **countdown
    rank** `countdownRank M Δ := M - Δ` **strictly decreases** (`M - (Δ + 2) < M - Δ`) whenever
    `Δ < M`.
    **Explicit Stopping-Boundary Requirement**: Once `M ≤ Δ`, natural-number subtraction saturates
    at `0` (`countdownRank_saturates_at_boundary`). Thus `countdownRank M` yields a complete
    refutation (`countdown_descent_complete_of_boundary_refuted`) only when paired with a boundary
    refutation theorem `∀ d, M ≤ d → ¬ Survives d`. -/
def countdownRank (M delta : Nat) : Nat :=
  M - delta

theorem countdownRank_strict_decrease {M delta : Nat} (hLt : delta < M) :
    countdownRank M (delta + 2) < countdownRank M delta := by
  unfold countdownRank
  omega

/-- **Stopping-Boundary Saturation Theorem (`0 sorry`)**:
    Once `M ≤ delta`, `countdownRank M delta = 0` and `countdownRank M (delta + 2) = 0`,
    confirming that `countdownRank` requires a boundary refutation at `M ≤ delta`. -/
theorem countdownRank_saturates_at_boundary {M delta : Nat} (hGe : M ≤ delta) :
    countdownRank M delta = 0 ∧ countdownRank M (delta + 2) = 0 := by
  unfold countdownRank
  omega

/-- Helper recursion for `countdown_descent_complete_of_boundary_refuted`. -/
theorem no_survivor_of_step_two_and_boundary_cap_aux
    (Survives : Nat → Prop) (M : Nat)
    (hStep : ∀ d, Survives d → Survives (d + 2))
    (hCap : ∀ d, M ≤ d → ¬ Survives d) :
    ∀ (r d : Nat), countdownRank M d ≤ r → ¬ Survives d
  | 0, d, hRank, hSurv => by
      unfold countdownRank at hRank
      have hGe : M ≤ d := by omega
      exact hCap d hGe hSurv
  | r + 1, d, hRank, hSurv => by
      by_cases hLt : d < M
      · have hNextSurv := hStep d hSurv
        have hDec := countdownRank_strict_decrease hLt
        have hNextLe : countdownRank M (d + 2) ≤ r := by omega
        exact no_survivor_of_step_two_and_boundary_cap_aux Survives M hStep hCap r (d + 2) hNextLe hNextSurv
      · have hGe : M ≤ d := by omega
        exact hCap d hGe hSurv

/-- **Complete Countdown Descent Under Stopping-Boundary Refutation (`0 sorry`)**:
    If `Survives : Nat → Prop` propagates via `d ↦ d + 2` (`hStep`) AND is refuted at or beyond
    the stopping boundary `M` (`hCap : ∀ d, M ≤ d → ¬ Survives d`), then `¬ Survives d` holds
    for all `d : Nat`. -/
theorem countdown_descent_complete_of_boundary_refuted
    (Survives : Nat → Prop) (M : Nat)
    (hStep : ∀ d, Survives d → Survives (d + 2))
    (hCap : ∀ d, M ≤ d → ¬ Survives d)
    (d : Nat) :
    ¬ Survives d :=
  no_survivor_of_step_two_and_boundary_cap_aux Survives M hStep hCap (countdownRank M d) d (Nat.le_refl _)

/-- **VLIW RAW-Hazard Light-Cone Readiness Predicate (`VLIW_OPTIMIZATION/modular/kernel_builder.py`, `0 sorry`)**:
    In `KernelBuilder._get_slot_dependencies`, an instruction slot can execute in the current bundle
    iff all of its `reads` have already been written (`reads ⊆ fixed`). For a Rule 30 sub-diagonal
    check `(s, j)` at `d = 2*n + 2 + s, r = s + j`, the maximum carrier index read in `b[n + k]`
    is `maxReadOffset s j = s + 1 + j / 2`. Thus `(s, j)` is RAW-safe at fixed prefix width `W`
    iff `s + 1 + j / 2 < W`. -/
def vliwSubDiagMaxReadOffset (s j : Nat) : Nat :=
  s + 1 + j / 2

def vliwSubDiagRawSafe (s j fixedWidth : Nat) : Bool :=
  decide (vliwSubDiagMaxReadOffset s j < fixedWidth)

theorem vliwSubDiagRawSafe_iff (s j fixedWidth : Nat) :
    vliwSubDiagRawSafe s j fixedWidth = true ↔ s + 1 + j / 2 < fixedWidth := by
  unfold vliwSubDiagRawSafe vliwSubDiagMaxReadOffset
  simp

#print axioms stepBoundaryBlock_matches_global
#print axioms wolfram_five_cell_example_00000
#print axioms wolfram_five_cell_example_10000
#print axioms internal_block_alone_not_closed
#print axioms stepBoundaryBlock_left_always_open
#print axioms stepBoundaryBlock_right_closed_of_last_true
#print axioms stepBoundaryBlock_right_open_of_last_false
#print axioms shrunkInterior_completely_closed
#print axioms no_admissible_state_of_strict_rank_descent
#print axioms problem1_of_block_tree_decreasing_rank
#print axioms countdownRank_strict_decrease
#print axioms countdownRank_saturates_at_boundary
#print axioms countdown_descent_complete_of_boundary_refuted
#print axioms vliwSubDiagRawSafe_iff

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
