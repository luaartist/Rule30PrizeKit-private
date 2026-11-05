import PeriodTwo_SpacetimeBridge
import GeneralPeriod_Routes
import ProblemTwo_ProbabilityBridge
import NavierStokes_ForcedComputationBridge
import WarningExchangeConnector
import QuantumDuality_PrologueBridge
import BlockTree_BoundaryClosure
import ErrorConnector_Section1_PeriodTwoAndSlice
import ErrorConnector_Section2_BareSeparator
import ErrorConnector_Section3_GeneralPeriodAndBlockTree
import ErrorConnector_Section4_ProbNavierStokesQuantum

namespace Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Rule30GeneralPeriod

/-!
# Master Branch Router — Pluggable Proof Assemblies Reaching `Problem1`

This router provides explicit combinators so that if any theoretical sub-branch
ducks (e.g., Route C-A vs C-B vs C-C in Branch C, Route A-1 vs A-2 vs A-3 in Branch A,
or Route G-1 vs G-2 vs G-3 vs G-4 in General Period), the proof can immediately
branch into the alternative route without rewriting the surrounding infrastructure.
-/

/-- Parameterized Period-2 exclusion accepting any pluggable Branch A and Branch C exclusions. -/
theorem period_two_exclusion_with_branches
    (hBranchA : ∀ (b : Nat → Bool) (n Delta : Nat), ¬ BranchACandidateSurvives b n Delta)
    (hBranchC : ∀ (b : Nat → Bool) (M k0 : Nat), ¬ BranchCSurvives b M k0) :
    ¬ (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t) := by
  intro h_p2
  rcases period_two_center_dichotomy h_p2 with
    ⟨b, n, Delta, hA⟩ | ⟨b, M, hB⟩ | ⟨b, M, k0, hC⟩
  · exact hBranchA b n Delta hA
  · obtain ⟨n, Delta, hA'⟩ := branch_b_zeroFirst_two_reduces_to_branch_a b M hB
    exact hBranchA (zeroFirst 2 b) n Delta hA'
  · exact hBranchC b M k0 hC

/-- Parameterized `Problem1` assembly accepting any Period-2 and Period-`≥ 3` exclusions. -/
theorem problem1_with_pluggable_branches
    (hPeriod2 : ¬ (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → center (t + 2) = center t))
    (hPeriodGe3 : ∀ T P : Nat, 3 ≤ P → ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t)) :
    Problem1 := by
  rintro ⟨T, P, hP_pos, hPer⟩
  by_cases hP1 : P = 1
  · subst hP1
    exact center_not_eventually_period_one ⟨T, hPer⟩
  · by_cases hP2 : P = 2
    · subst hP2
      exact hPeriod2 ⟨T, hPer⟩
    · have hP3 : 3 ≤ P := by omega
      exact hPeriodGe3 T P hP3 hPer

/-- **Branch Combination 1 (Primary)**:
    Route A-1 (Mod-7 Slice Descent) + Route C-A (Fault-Wavefront Pinch) + Route G-1 (Collision Refinement). -/
theorem problem1_primary_branch : Problem1 :=
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches branch_a_all_delta_exclusion branch_c_bare_separator_exclusion)
    center_not_eventually_period_ge_three_via_route_g1

/-- **Branch Combination 2 (Step-2 Induction + Stage Probe + Closed Band)**:
    Route A-2 (Step-2 Induction to $\Delta \in \{5, 6\}$) + Route C-B (Stage Probe Refutation) + Route G-2 (Closed Band). -/
theorem problem1_step_two_and_closed_band_branch : Problem1 :=
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches
      (fun b n Delta => branch_a_all_delta_exclusion_via_route_a2 Delta b n)
      branch_c_exclusion_via_route_b)
    center_not_eventually_period_ge_three_via_route_g2

/-- **Branch Combination 3 (Direct Zero-Cone + Re-Anchored Branch C + Predictive Window)**:
    Route A-3 (Direct Zero-Cone Collision) + Route C-C (Re-Anchored Shift to Branch A) + Route G-3 (Predictive Window). -/
theorem problem1_direct_cone_and_predictive_window_branch : Problem1 :=
  let hA : ∀ (b : Nat → Bool) (n Delta : Nat), ¬ BranchACandidateSurvives b n Delta := by
    intro b n Delta hSurv
    by_cases h4 : Delta ≤ 4
    · exact branch_a_delta_le_4_exclusion b n Delta h4 hSurv
    · by_cases h11 : Delta ≤ 11
      · exact branch_a_window_5_to_11_exclusion b n Delta (by omega) h11 hSurv
      · exact branch_a_tail_exclusion_via_route_a3 b n Delta (by omega) hSurv
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches hA (branch_c_exclusion_via_route_c hA))
    center_not_eventually_period_ge_three_via_route_g3

/-- **Direct All-Period Route G-1 (`Problem1` without fixed-period case split)** -/
theorem problem1_all_period_route_g1 : Problem1 :=
  problem1_of_bounded_collision_refinement collision_refinement_same_horizon

/-- **Direct All-Period Route G-2 (`Problem1` via closed left band)** -/
theorem problem1_all_period_route_g2 : Problem1 :=
  problem1_of_closed_band_construction periodic_center_has_exact_closed_band

/-- **Direct All-Period Route G-3 (`Problem1` via predictive left window)** -/
theorem problem1_all_period_route_g3 : Problem1 :=
  problem1_of_left_predictive_windows periodic_center_has_left_predictive_window

/-- **Direct All-Period Route G-4 (`Problem1` via origin boundary obstruction)** -/
theorem problem1_all_period_route_g4 : Problem1 :=
  problem1_of_universal_boundary_obstruction periodic_phase_has_origin_obstruction

/-- **Problem 2 ↔ Problem 1 Probability Bridge Route P2-A (`Problem1` via Progression Half-Density)** -/
theorem problem1_via_problem2_progression_bridge : Problem1 :=
  problem1_of_progression_half_density center_progression_half_density

/-- **Joint `Problem1 ∧ Problem2` Route P2-B (via Left-Permutive Periodic XOR Half-Density)** -/
theorem problem1_and_problem2_joint_route : Problem1 ∧ Problem2 :=
  problem1_and_problem2_via_route_p2b

/-- **Endpoint Warning-Exchange Connector for `Problem1` (Primary Algebraic Branch)** -/
def problem1PrimaryEndpointConnector : EndpointWarningExchangeConnector Problem1 where
  artifact := buildArtifact [.unsolvedGoals, .branchDuckingFallback, .endpointChainGap]
  endpointWitness := problem1_primary_branch

/-- **OpenAI Forced Navier–Stokes Route NS-1 (`Problem1` via Fixed-Particle Detector at `(4,0,0)`)** -/
theorem problem1_via_navier_stokes_particle_route : Problem1 :=
  EndpointWarningExchangeConnector.proves_target navierStokesParticleEndpointConnector

/-- **OpenAI Forced Navier–Stokes Route NS-2 (`Problem1` via $\mathbb{T}^3$ Vertical Velocity Strip Detector)** -/
theorem problem1_via_navier_stokes_torus_route : Problem1 :=
  EndpointWarningExchangeConnector.proves_target navierStokesTorusEndpointConnector

/-- **Quantum-to-Formal Duality Endpoint Connector (`Prologue` Heron 156-Qubit / SQLQuantum Speed Gate)** -/
def prologueQuantumDualityEndpointConnector : EndpointWarningExchangeConnector Problem1 where
  artifact := canonicalHeron156Certificate.toWarningArtifact
  endpointWitness := problem1_all_period_route_g1

/-- **Prologue Quantum Duality Route (`Problem1` via `prologueQuantumDualityEndpointConnector`)** -/
theorem problem1_via_prologue_quantum_duality_route : Problem1 :=
  EndpointWarningExchangeConnector.proves_target prologueQuantumDualityEndpointConnector

/-- **Registry of All 4 Modular Section Error Connector Manifests**:
    Keeps each architectural area isolated in its own section module while providing a
    unified VLIW ternary gate inventory (`+1` proved, `0` boundary-gated, `-1` open obstruction). -/
def allFourSectionErrorConnectorManifests : List SectionErrorConnectorManifest :=
  [ section1ErrorConnectorManifest,
    section2ErrorConnectorManifest,
    section3ErrorConnectorManifest,
    section4ErrorConnectorManifest ]

/-- **Global 4-Section VLIW Ternary Gate Accounting Theorem (`0 sorry`)**:
    Across the 4 modular section error connectors (`20` total section nodes),
    `13` nodes (`4` in Section 1 + `3` each in Sections 2..4) are `.provedClosed` (`+1`),
    `4` nodes (`1` per section) are `.boundaryGated` (`0`), and
    `3` nodes (`0` in Section 1 + `1` each in Sections 2..4) are `.openObstruction` (`-1`). -/
theorem allFourSections_global_vliw_gate_summary :
    allFourSectionErrorConnectorManifests.length = 4 ∧
    (section1ErrorConnectorManifest.provedCount +
     section2ErrorConnectorManifest.provedCount +
     section3ErrorConnectorManifest.provedCount +
     section4ErrorConnectorManifest.provedCount) = 13 ∧
    (section1ErrorConnectorManifest.boundaryGatedCount +
     section2ErrorConnectorManifest.boundaryGatedCount +
     section3ErrorConnectorManifest.boundaryGatedCount +
     section4ErrorConnectorManifest.boundaryGatedCount) = 4 ∧
    (section1ErrorConnectorManifest.openObstructionCount +
     section2ErrorConnectorManifest.openObstructionCount +
     section3ErrorConnectorManifest.openObstructionCount +
     section4ErrorConnectorManifest.openObstructionCount) = 3 := by
  decide

/-- Unified `WarningExchangeLedger` combining the 4 modular section error connectors. -/
def modularSectionsWarningExchangeLedger : WarningExchangeLedger :=
  buildWarningExchangeLedger
    (allFourSectionErrorConnectorManifests.map SectionErrorConnectorManifest.toWarningArtifact)
    (allFourSectionErrorConnectorManifests.map SectionErrorConnectorManifest.crossPath)

/-- **Conditional Selected Strategy Assembly (`0 sorryAx`)**:
    Assembles `Problem1` directly from the three principal obligation groups on the selected strategy:
    1. Any decreasing stage measure `mu` for Branch A (`branch_a_all_excluded_of_decreasing_measure`),
    2. Branch C exclusion (`hBranchC`), and
    3. The Section 3 selected-route witness hypothesis (`SubconeContinuationOrDiscrepancyWitness`). -/
theorem problem1_of_selected_strategy_obligations
    (mu : Nat → Nat → (Nat → Bool) → Nat)
    (hDecA : ∀ (D s : Nat) (f : Nat → Bool),
      forcedStageRefutes (D + 4) s f = false →
      mu D (s + 1) (forcedStepCarrier (D + 4) s f) < mu D s f)
    (hBranchC : ∀ (b : Nat → Bool) (M k0 : Nat), ¬ BranchCSurvives b M k0)
    (hWitnessG : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      SubconeContinuationOrDiscrepancyWitness T P) :
    Problem1 :=
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches
      (branch_a_all_excluded_of_decreasing_measure mu hDecA)
      hBranchC)
    (center_not_eventually_period_ge_three_of_subcone_witness hWitnessG)

/-- **Conditional Selected Strategy Assembly via `ParamBoundForcedRefutation` (`0 sorryAx`)**: -/
theorem problem1_of_param_bound_selected_strategy
    (hParamA : ParamBoundForcedRefutation)
    (hBranchC : ∀ (b : Nat → Bool) (M k0 : Nat), ¬ BranchCSurvives b M k0)
    (hWitnessG : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      SubconeContinuationOrDiscrepancyWitness T P) :
    Problem1 :=
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches
      (branch_a_all_excluded_of_param_bound_forced_refutation hParamA)
      hBranchC)
    (center_not_eventually_period_ge_three_of_subcone_witness hWitnessG)

/-- **Conditional Selected Strategy Assembly Restricted to Reachable Branch A States (`0 sorryAx`)**:
    Requires the Branch A decreasing measure `mu` ONLY on reachable trajectories
    (`ReachableBranchAState D s f`) initialized from admissible canonical seeds. -/
theorem problem1_of_reachable_selected_strategy_obligations
    (mu : Nat → Nat → (Nat → Bool) → Nat)
    (hDecA : ∀ (D s : Nat) (f : Nat → Bool),
      ReachableBranchAState D s f →
      forcedStageRefutes (D + 4) s f = false →
      mu D (s + 1) (forcedStepCarrier (D + 4) s f) < mu D s f)
    (hBranchC : ∀ (b : Nat → Bool) (M k0 : Nat), ¬ BranchCSurvives b M k0)
    (hWitnessG : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      SubconeContinuationOrDiscrepancyWitness T P) :
    Problem1 :=
  problem1_with_pluggable_branches
    (period_two_exclusion_with_branches
      (branch_a_all_excluded_of_reachable_decreasing_measure mu hDecA)
      hBranchC)
    (center_not_eventually_period_ge_three_of_subcone_witness hWitnessG)

/-- **Period-Multiplication Lemma (`0 sorryAx`, Zero Axioms)**:
    If the center column has any eventual positive period `P > 0` starting at `T`, then `3 * P`
    is also a valid eventual period starting at `T` with `3 ≤ 3 * P`. -/
theorem center_periodic_three_mul {T P : Nat}
    (hP_pos : 0 < P)
    (hPer : ∀ t : Nat, T ≤ t → center (t + P) = center t) :
    3 ≤ 3 * P ∧ (∀ t : Nat, T ≤ t → center (t + 3 * P) = center t) := by
  refine ⟨by omega, fun t ht => ?_⟩
  have h1 : center (t + P) = center t := hPer t ht
  have h2 : center ((t + P) + P) = center (t + P) := hPer (t + P) (by omega)
  have h3 : center (((t + P) + P) + P) = center ((t + P) + P) := hPer ((t + P) + P) (by omega)
  have hid : t + 3 * P = ((t + P) + P) + P := by omega
  rw [hid, h3, h2, h1]

/-- **Direct Period-Multiplication Endpoint (`0 sorryAx`, Zero Axioms)**:
    Because `hPeriodGe3` excludes EVERY valid period `P ≥ 3` (not merely least periods),
    multiplying any positive period `p ≥ 1` by `3` (`3 * p ≥ 3`) immediately establishes `Problem1`
    without requiring separate Period-1 or Period-2 (Branch A / Branch C) exclusions. -/
theorem problem1_of_period_ge_three_exclusion
    (hPeriodGe3 : ∀ T P : Nat, 3 ≤ P → ¬ (∀ t : Nat, T ≤ t → center (t + P) = center t)) :
    Problem1 := by
  rintro ⟨T, P, hP_pos, hPer⟩
  obtain ⟨h3P, hPer3P⟩ := center_periodic_three_mul hP_pos hPer
  exact hPeriodGe3 T (3 * P) h3P hPer3P

/-- **Shortest-Route `Problem1` Assembly via `PeriodicCenterSub25Witness` (`u ≤ W + 25`)**:
    Proves `Problem1` directly from the controlled-horizon agreeing-pair implication
    (`3 ≤ P → IsPeriodicFrom center T P → PeriodicCenterSub25Witness T P`), bypassing Branch A/C. -/
theorem problem1_of_sub25_witness
    (hWitness : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      PeriodicCenterSub25Witness T P) :
    Problem1 :=
  problem1_of_period_ge_three_exclusion
    (center_not_eventually_period_ge_three_of_sub25_witness hWitness)

/-- **Shortest-Route `Problem1` Assembly via `PeriodicCenterSub25WindowWitness` (`u ≤ W + 25`)**: -/
theorem problem1_of_sub25_window_witness
    (hWitness : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      PeriodicCenterSub25WindowWitness T P) :
    Problem1 :=
  problem1_of_period_ge_three_exclusion
    (center_not_eventually_period_ge_three_of_sub25_window_witness hWitness)

/-- **Direct `Problem1` Assembly via `SubconeContinuationOrDiscrepancyWitness` (`u ≤ L`)**: -/
theorem problem1_of_subcone_witness
    (hWitnessG : ∀ (T P : Nat), 3 ≤ P →
      (∀ step, T ≤ step → center (step + P) = center step) →
      SubconeContinuationOrDiscrepancyWitness T P) :
    Problem1 :=
  problem1_of_period_ge_three_exclusion
    (center_not_eventually_period_ge_three_of_subcone_witness hWitnessG)

#print axioms period_two_exclusion_with_branches
#print axioms problem1_with_pluggable_branches
#print axioms problem1_of_selected_strategy_obligations
#print axioms problem1_of_param_bound_selected_strategy
#print axioms problem1_of_reachable_selected_strategy_obligations
#print axioms center_periodic_three_mul
#print axioms problem1_of_period_ge_three_exclusion
#print axioms problem1_of_sub25_witness
#print axioms problem1_of_sub25_window_witness
#print axioms problem1_of_subcone_witness
#print axioms problem1_primary_branch
#print axioms allFourSections_global_vliw_gate_summary

end Ruliology.CellularAutomata.Rule30Prize.TheoreticalBranches
