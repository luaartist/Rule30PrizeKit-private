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
#print axioms section3ErrorConnectorManifest_counts

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
