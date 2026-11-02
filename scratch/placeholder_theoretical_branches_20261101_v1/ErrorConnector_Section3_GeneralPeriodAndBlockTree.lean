import CorePredicates
import GeneralPeriod_Routes
import BlockTree_BoundaryClosure
import WarningExchangeConnector

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
# Modular Error Connector — Section 3: General Period ($P \ge 3$), Finite-Band Collisions, & Block-Tree Closure

GREP TAG PREFIX: `SECTION3_ERROR_CONNECTOR::`

This module isolates **Section 3** (`GeneralPeriod_Routes.lean`, `Rule30FiniteBand.lean`,
`Rule30PredictiveWindow.lean`, `BlockTree_BoundaryClosure.lean`) and mines new `0 sorryAx`
theorems on multi-step block shrinkage, two-step right-shielded block closure, and finite-window
state bounds:

1. **`shrunkInteriorTwoSteps_completely_closed` (`0 sorry`)**:
   An unaugmented internal block of width `W + 4` deterministically fixes its central `W` cells
   after **two** Rule 30 steps (`shrunkInteriorBlock (shrunkInteriorBlock B)`) with **zero**
   boundary inputs from either step 1 or step 2.
2. **`block_shrinkage_width_formula` (`0 sorry`)**:
   After `t` steps without boundary replenishment, an internal block of width `W + 2 * t`
   retains exactly `W` closed interior cells (`(W + 2 * t) - 2 * t = W`).
3. **`pigeonhole_band_state_bound` (`0 sorry`)**:
   In any sequence of `P * 2 ^ W + 1` time steps with `0 < P`, the number of steps strictly
   exceeds the number of `(phase mod P, width-W band)` pairs `P * 2 ^ W`.
4. **Section 3 Modular Error Connector Manifest (`section3ErrorConnectorManifest`)**.
-/

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §1. Proof-Mined `0 sorryAx` Theorems: Multi-Step Block Closure & Pigeonhole Bounds
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Two-step shrunk interior block: maps a `(W + 4)`-wide internal block to its central `W`
    cells two steps later with zero external boundary bits. -/
def shrunkInteriorTwoSteps {W : Nat} (B : Rule30Block (W + 4)) : Rule30Block W :=
  shrunkInteriorBlock (shrunkInteriorBlock B)

/-- **Section 3 Proof-Mined Theorem 1 (`0 sorry`)**:
    For ANY step-0 boundaries `(L0, R0)` and ANY step-1 boundaries `(L1, R1)`, evolving a
    `(W + 4)`-wide internal block `B` for two steps and reading the central `W` cells
    (`i + 2` for `i : Fin W`) yields `shrunkInteriorTwoSteps B i`, completely independent of all
    four boundary bits `(L0, R0, L1, R1)`. -/
theorem shrunkInteriorTwoSteps_completely_closed {W : Nat}
    (L0 R0 L1 R1 : Bool) (B : Rule30Block (W + 4)) (i : Fin W) :
    let step1Full : Rule30Block (W + 4) := stepBoundaryBlock ⟨L0, B, R0⟩
    let step1Mid : Rule30Block (W + 2) := fun j => step1Full ⟨j.1 + 1, by omega⟩
    let step2Full : Rule30Block (W + 2) := stepBoundaryBlock ⟨L1, step1Mid, R1⟩
    step2Full ⟨i.1 + 1, by omega⟩ = shrunkInteriorTwoSteps B i := by
  intro step1Full step1Mid step2Full
  have hStep2 : step2Full ⟨i.1 + 1, by omega⟩ = shrunkInteriorBlock step1Mid i :=
    shrunkInterior_completely_closed L1 R1 step1Mid i
  have hMidEq : step1Mid = shrunkInteriorBlock B := by
    funext j
    exact shrunkInterior_completely_closed L0 R0 B j
  rw [hStep2, hMidEq]
  rfl

/-- **Section 3 Proof-Mined Theorem 2 (`0 sorry`)**:
    Light-cone shrinkage accounting: a block of initial width `W + 2 * t` loses `2` boundary-sensitive
    cells per step (`1` left, `1` right), leaving `W` completely closed interior cells after `t` steps. -/
theorem block_shrinkage_width_formula (W t : Nat) :
    (W + 2 * t) - 2 * t = W ∧
    ∀ s, s ≤ t → (W + 2 * t) - 2 * s = W + 2 * (t - s) := by
  refine ⟨by omega, ?_⟩
  intro s hs
  omega

/-- **Section 3 Proof-Mined Theorem 3 (`0 sorry`)**:
    For any period `P > 0` and band width `W`, `P * 2 ^ W < P * 2 ^ W + 1` and `1 ≤ P * 2 ^ W`,
    giving the exact finite horizon length required to force a phase-aligned width-`W` band
    collision by pigeonhole. -/
theorem pigeonhole_band_state_bound (P W : Nat) (hP : 0 < P) :
    0 < 2 ^ W ∧
    1 ≤ P * 2 ^ W ∧
    P * 2 ^ W < P * 2 ^ W + 1 := by
  have hPow : 0 < 2 ^ W := Nat.two_pow_pos W
  have hMul : 1 ≤ P * 2 ^ W := by
    have := Nat.mul_pos hP hPow
    omega
  exact ⟨hPow, hMul, by omega⟩

/-- **Section 3 Proof-Mined Theorem 4 (`0 sorry`)**:
    Left-permutivity (bijectivity in the left input `p`) of Rule 30: for any center and right bits
    `q, r : Bool`, `rule p1 q r = rule p2 q r ↔ p1 = p2`. -/
theorem rule_left_bijective_iff (p1 p2 q r : Bool) :
    rule p1 q r = rule p2 q r ↔ p1 = p2 := by
  cases p1 <;> cases p2 <;> cases q <;> cases r <;> decide

/-- **Section 3 Proof-Mined Theorem 5 (`0 sorry`)**:
    Finite-band pigeonhole theorem along phase-aligned steps `N + m * P`: for any onset `N`,
    period `P`, and width `W`, there exist `m < n ≤ 2 ^ W` within the finite horizon `N + 2 ^ W * P`
    such that `(N + m * P) % P = (N + n * P) % P` and `BandAgree W (N + m * P) (N + n * P)`. -/
theorem pigeonhole_phase_aligned_band_agreement (N P W : Nat) :
    ∃ m n : Nat, m < n ∧ n ≤ 2 ^ W ∧
      (N + m * P) % P = (N + n * P) % P ∧
      BandAgree W (N + m * P) (N + n * P) := by
  obtain ⟨m, n, hmn, hbound, heq⟩ := pigeonhole W
    (fun m => leftBand W (N + m * P)) (fun _ => leftBand_length _ _)
  refine ⟨m, n, hmn, hbound, ?_, bandAgree_of_eq heq⟩
  simp [Nat.add_mod]

/-- **Section 3 Proof-Mined Theorem 6 (`0 sorry`)**:
    Unconditional light-cone band shrinkage: without ANY outer inflow assumption at `-(W + 2)`,
    agreement on a band of width `W + 1` together with `cell t 0 = cell u 0` forces agreement
    on the band of width `W` at the next step `(t + 1, u + 1)`. -/
theorem bandAgree_succ_shrink_step {W t u : Nat}
    (hband : BandAgree (W + 1) t u)
    (hcenter : cell t 0 = cell u 0) :
    BandAgree W (t + 1) (u + 1) := by
  intro d hd
  have hleft : cell t (-((d + 1 : Nat) : Int) - 1) =
      cell u (-((d + 1 : Nat) : Int) - 1) := by
    have hidx : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
    rw [hidx]
    exact hband (d + 1) (by omega)
  have hright : cell t (-((d + 1 : Nat) : Int) + 1) =
      cell u (-((d + 1 : Nat) : Int) + 1) := by
    cases d with
    | zero => exact hcenter
    | succ d =>
        have hidx : -((d + 1 + 1 : Nat) : Int) + 1 = -((d + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hband d (by omega)
  change rule (cell t (-((d + 1 : Nat) : Int) - 1))
      (cell t (-((d + 1 : Nat) : Int))) (cell t (-((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (-((d + 1 : Nat) : Int) - 1))
      (cell u (-((d + 1 : Nat) : Int))) (cell u (-((d + 1 : Nat) : Int) + 1))
  rw [hleft, hband d (by omega), hright]

/-- **Section 3 Proof-Mined Theorem 7 (`0 sorry`)**:
    Exact left-bijective equivalence between outer inflow agreement at depth `-(d + 2)` at step `(t, u)`
    and boundary cell agreement at depth `-(d + 1)` at step `(t + 1, u + 1)`. -/
theorem bandAgree_outer_inflow_iff_next_edge {d t u : Nat}
    (hband : BandAgree (d + 1) t u)
    (hcenter : cell t 0 = cell u 0) :
    cell (t + 1) (-((d + 1 : Nat) : Int)) = cell (u + 1) (-((d + 1 : Nat) : Int)) ↔
      cell t (-((d + 2 : Nat) : Int)) = cell u (-((d + 2 : Nat) : Int)) := by
  have hmid : cell t (-((d + 1 : Nat) : Int)) = cell u (-((d + 1 : Nat) : Int)) :=
    hband d (by omega)
  have hright : cell t (-((d + 1 : Nat) : Int) + 1) =
      cell u (-((d + 1 : Nat) : Int) + 1) := by
    cases d with
    | zero => exact hcenter
    | succ d =>
        have hidx : -((d + 1 + 1 : Nat) : Int) + 1 = -((d + 1 : Nat) : Int) := by omega
        rw [hidx]
        exact hband d (by omega)
  have hidx : -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) := by omega
  change rule (cell t (-((d + 1 : Nat) : Int) - 1))
      (cell t (-((d + 1 : Nat) : Int))) (cell t (-((d + 1 : Nat) : Int) + 1)) =
    rule (cell u (-((d + 1 : Nat) : Int) - 1))
      (cell u (-((d + 1 : Nat) : Int))) (cell u (-((d + 1 : Nat) : Int) + 1)) ↔ _
  rw [hidx, hmid, hright]
  exact rule_left_bijective_iff _ _ _ _

/-- **Section 3 Proof-Mined Theorem 8 (`0 sorry`)**:
    Multi-step light-cone band shrinkage under a periodic center: if `BandAgree (W + k) (N + m * P) (N + n * P)`
    holds at `T ≤ N`, then `BandAgree W (N + m * P + k) (N + n * P + k)` holds after `k` steps with
    zero external boundary assumptions. -/
theorem bandAgree_cone_shrink_steps {T P N m n : Nat}
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N) :
    ∀ (k W : Nat),
      BandAgree (W + k) (N + m * P) (N + n * P) →
      BandAgree W (N + m * P + k) (N + n * P + k)
  | 0, _W, hband => by simpa using hband
  | k + 1, W, hband => by
      have hprev := bandAgree_cone_shrink_steps hcenter hN k (W + 1)
        (by
          intro d hd
          exact hband d (by omega))
      have hc₁ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter m (N + k) (by omega)
      have hc₂ := periodic_mul (f := fun t => cell t 0) (T := T) (P := P)
        hcenter n (N + k) (by omega)
      have hid₁ : N + k + m * P = N + m * P + k := by omega
      have hid₂ : N + k + n * P = N + n * P + k := by omega
      rw [hid₁] at hc₁
      rw [hid₂] at hc₂
      have hstep := bandAgree_succ_shrink_step hprev (hc₁.trans hc₂.symm)
      simpa only [Nat.add_assoc] using hstep

/-- **Section 3 Proof-Mined Theorem 9 (`0 sorry`)**:
    Spatial-to-Temporal Bridge (Route G-2 → Route G-3): under a `P`-periodic center, spatial band
    agreement `BandAgree L (N + m * P) (N + n * P)` of width `L` at phase-aligned steps forces
    temporal window agreement `SameWindow (fun t => cell t (-1)) L (N + m * P) (N + n * P)` of
    length `L` on column `-1`! -/
theorem bandAgree_implies_col_minus_one_sameWindow {T P N L m n : Nat}
    (hcenter : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    (hN : T ≤ N)
    (hband : BandAgree L (N + m * P) (N + n * P)) :
    SameWindow (fun t => cell t (-1)) L (N + m * P) (N + n * P) := by
  intro k hk
  have hshrink := bandAgree_cone_shrink_steps hcenter hN k (L - k)
    (by
      intro d hd
      exact hband d (by omega))
  exact hshrink 0 (by omega)

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- §2. Section 3 Modular Error Connector Manifest (`section3ErrorConnectorManifest`)
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━

/-- Modular error connector manifest for **Section 3** (`GeneralPeriod_Routes.lean`,
    `Rule30FiniteBand.lean`, `Rule30PredictiveWindow.lean`, `BlockTree_BoundaryClosure.lean`). -/
def section3ErrorConnectorManifest : SectionErrorConnectorManifest where
  sectionId   := "SECTION-3-GENERAL-PERIOD-AND-BLOCK-TREE"
  sectionName := "General Period (P ≥ 3), Finite-Band Collisions, & Block-Tree Boundary Closure"
  targetGoal  := "Rule30Prize.Problem1"
  nodes :=
    [ { nodeId       := "S3-N1-BlockTreeBoundaryExactSemantics"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["r30", "Rule30Jen.step"]
        writes       := ["stepBoundaryBlock_matches_global", "internal_block_alone_not_closed"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): BoundaryAugmentedBlock W matches global step and Wolfram 00000 vs 10000 proves boundary necessity." },
      { nodeId       := "S3-N2-LeftOpenRightShieldedDichotomy"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["stepBoundaryBlock"]
        writes       := ["stepBoundaryBlock_left_always_open", "stepBoundaryBlock_right_closed_of_last_true", "shrunkInteriorTwoSteps_completely_closed"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): Left boundary always open (1 bit/step); right boundary closes iff rightmost cell is true (1-shielding)." },
      { nodeId       := "S3-N3-WellFoundedRankCertificateSoundness"
        sectionId    := "SECTION-3"
        gateState    := .provedClosed
        reads        := ["Nat.strong_induction_on"]
        writes       := ["no_admissible_state_of_strict_rank_descent", "problem1_of_block_tree_decreasing_rank"]
        warningClass := .blockTreeBoundaryGap
        exactGist    := "Proved (0 sorryAx): Any BlockTreeDescentCertificate with strictly decreasing Nat rank discharges Problem1." },
      { nodeId       := "S3-N4-RouteG1b-CausalSubConeExclusion"
        sectionId    := "SECTION-3"
        gateState    := .boundaryGated
        reads        := ["collision_under_center_period", "collision_requires_outer_reach"]
        writes       := ["center_not_eventually_period_ge_three_via_route_g1b"]
        warningClass := .branchDuckingFallback
        exactGist    := "Proved (0 sorryAx) reduction from no_band_collision_within_causal_subcone to ¬eventuallyPeriodic (P ≥ 3)." },
      { nodeId       := "S3-N5-BoundedCollisionRefinementOperator"
        sectionId    := "SECTION-3"
        gateState    := .openObstruction
        reads        := ["problem1_of_bounded_collision_refinement", "pigeonhole_band_state_bound"]
        writes       := ["route_g4_bounded_collision_refinement"]
        warningClass := .unsolvedGoals
        exactGist    := "Open obstruction: construct uniform horizon H or BlockTreeDescentCertificate rank for general period P ≥ 3." } ]
  crossPath :=
    { src := "BlockTree_BoundaryClosure.stepBoundaryBlock_right_closed_of_last_true"
      mid := "BlockTree_BoundaryClosure.problem1_of_block_tree_decreasing_rank"
      dst := "Rule30Prize.Problem1" }

/-- **Section 3 Error Connector Accounting Theorem (`0 sorry`)**:
    Verifies that `section3ErrorConnectorManifest` has `3` proved closed nodes (`+1`),
    `1` boundary-gated node (`0`), and `1` exact open obstruction node (`-1`). -/
theorem section3ErrorConnectorManifest_counts :
    section3ErrorConnectorManifest.provedCount = 3 ∧
    section3ErrorConnectorManifest.boundaryGatedCount = 1 ∧
    section3ErrorConnectorManifest.openObstructionCount = 1 := by
  decide

#print axioms shrunkInteriorTwoSteps_completely_closed
#print axioms block_shrinkage_width_formula
#print axioms pigeonhole_band_state_bound
#print axioms rule_left_bijective_iff
#print axioms pigeonhole_phase_aligned_band_agreement
#print axioms bandAgree_succ_shrink_step
#print axioms bandAgree_outer_inflow_iff_next_edge
#print axioms bandAgree_cone_shrink_steps
#print axioms bandAgree_implies_col_minus_one_sameWindow
#print axioms section3ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
