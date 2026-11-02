# Theoretical Branching & `sorry` Decomposition Guide

This workspace (`scratch/placeholder_theoretical_branches_20261101_v1/`) isolates every placeholder cluster from `Rule30FullProofWiringMap.lean` into its own modular Lean 4 file with:
1. **Proved structural/cone foundations** (`reconLeft_cone_locality`, `subDiag_cone_locality`, `branch_c_alternating_triangle_rigidity`, `branch_a_zero_prefix_cone_rigidity`, `zeroFirst_preserves_golden_mean`), and
2. **Multiple pluggable theoretical routes per placeholder** so that if one proof route "ducks" (encounters an obstruction or requires a stronger invariant), we can branch out into sub-lemmas or branch in an alternative route via `MasterBranchRouter.lean`.

---

## 1. Module Architecture & Branching Map

```mermaid
flowchart TD
    Core["CorePredicates.lean\nProved: reconLeft_cone_locality, subDiag_cone_locality"]

    subgraph BC["Cluster 1: BranchC_BareSeparator.lean (R30-BR-130)"]
        BC_Proved["Proved Foundation:\nbranch_c_alternating_triangle_rigidity\nbranch_c_subdiag_bounded_pinch\nno_adjacent_ones_of_golden_mean"]
        BC_A["Route C-A: Fault-Wavefront Parity Pinch\nfault_line_initial_defect +\ndefect_propagation_forces_adjacent_ones"]
        BC_B["Route C-B: Direct Stage-Horizon Probe Failure\nbranch_c_route_b_stage_probe_refutation"]
        BC_C["Route C-C: Re-Anchored Shift to Branch A\nbranch_c_route_c_reduces_to_branch_a"]
        BC_Proved --> BC_A
        BC_Proved --> BC_B
        BC_Proved --> BC_C
    end

    subgraph BASlice["Cluster 2: BranchA_SliceCertificates.lean (Delta <= 11)"]
        BA_Le4["Low Slices Delta = 0..4\ndelta0..delta4_branch_a_exclusion ->\nbranch_a_delta_le_4_exclusion (Proved Dispatch)"]
        BA_5_11["Slice Certificates Delta = 5..11\nslice_certificate_refutes_branch_a (Proved) +\ndelta5..delta11_certificate_valid ->\nbranch_a_window_5_to_11_exclusion (Proved Dispatch)"]
    end

    subgraph BATail["Cluster 3: BranchA_TailDescent.lean (R30-BR-120, Delta >= 12)"]
        BA_Cone["Proved Foundation:\nbranch_a_zero_prefix_cone_rigidity"]
        BA_R1["Route A-1: Mod-7 Canonical Slice Descent\nbranch_a_tail_wavefront_descent -> Delta' in [5, 11]"]
        BA_R2["Route A-2: Step-2 Inductive Descent (Delta -> Delta - 2)\nbranch_a_step_two_descent + Proved Strong Induction\n(Only needs Delta <= 6!)"]
        BA_R3["Route A-3: Direct Zero-Cone Stage Collision\nbranch_a_route_a3_direct_stage_collision"]
        BA_Cone --> BA_R1
        BA_Cone --> BA_R2
        BA_Cone --> BA_R3
    end

    subgraph P2Bridge["Cluster 4: PeriodTwo_SpacetimeBridge.lean (R30-BR-140)"]
        P2_Proved["Proved Foundation:\nzeroFirst_preserves_golden_mean\nzeroFirst_one_at_zero"]
        P2_Leaves["Leaf Bridges:\nperiod_two_aligned_onset\nright_col_carrier_golden_mean\nreconLeft_eq_spacetime_cell\nright_col_carrier_subdiag_j1_pinning\nbit0_shielding_preserves_subdiag\nshielded_carrier_three_way_dichotomy"]
        P2_Proved --> P2_Leaves
    end

    subgraph GP["Cluster 5: GeneralPeriod_Routes.lean (P >= 3 & All P > 0)"]
        GP_G1["Route G-1: Horizon-Preserving Collision Refinement\nband_collision_width_step_within_horizon"]
        GP_G2["Route G-2: Canonical Closed Left Band\nperiodic_center_induces_canonical_band_closed"]
        GP_G3["Route G-3: Predictive Left-Neighbor Window\nperiodic_center_induces_left_predictive_window"]
        GP_G4["Route G-4: Origin Boundary Obstruction\nperiodic_phase_witnesses_exterior_one"]
    end

    subgraph P2Prob["Cluster 6: ProblemTwo_ProbabilityBridge.lean (Problem2 <-> Problem1 & Probability)"]
        P2P_Proved["Proved Foundations (0 sorry):\nproblem2_iff_halfDensity\nnot_eventually_constant_of_halfDensity\nproblem1_and_problem2_of_progression_half_density\nproblem1_and_problem2_of_periodic_xor_half_density"]
        P2P_A["Route P2-A: Progression Half-Density\ncenter_progression_half_density"]
        P2P_B["Route P2-B: Periodic XOR Half-Density\ncenter_periodic_xor_half_density"]
        P2P_Proved --> P2P_A
        P2P_Proved --> P2P_B
    end

    subgraph NS376["Cluster 7: NavierStokes_ForcedComputationBridge.lean (OpenAI 376 & 5D Villarceau)"]
        NS_Proved["Proved Foundations (0 sorry):\nproblem1_iff_all_period_violation_machines_halt\nproblem1_of_openai_particle_detector\nproblem1_of_openai_torus_velocity_event\nvillarceau_quartic_factorization\nvillarceau_two_circle_split_iff"]
        NS_R1["Route NS-1: Fixed-Particle Detector at (4,0,0)\nrule30_particle_enters_detector_box"]
        NS_R2["Route NS-2: Toroidal Velocity Strip on T^3\nrule30_torus_velocity_strip_event"]
        NS_Proved --> NS_R1
        NS_Proved --> NS_R2
    end

    subgraph WEC["Cluster 8: WarningExchangeConnector.lean (Yang-Mills Warning System)"]
        WEC_Core["Proved Connector Engine (0 sorry):\nWarningClass, ProofObligation, WarningExchangeArtifact\nConnectorTopology, CrossPath, MixtureExpertCompatibilityDerivation\nWarningExchangeLedger, EndpointWarningExchangeConnector.proves_target"]
        WEC_Joint["Joint Endpoint Connectors:\nproblem1PrimaryEndpointConnector\nproblem2EndpointConnector\njointProblem1AndProblem2EndpointConnector\nnavierStokesParticleEndpointConnector\nnavierStokesTorusEndpointConnector"]
        WEC_Core --> WEC_Joint
    end

    subgraph QDP["Cluster 9: QuantumDuality_PrologueBridge.lean (Prologue Quantum-to-Formal Duality)"]
        QDP_L1["Layer 1 (0 sorry): VLIW 12-ALU / 6-VALU <-> r30\nvliwRule30AluEval_eq_r30\nvliwRule30AluEval_recover_left_involution\nvliw_cycle_gap_factorization (1338 - 1303 = 5 * 7)"]
        QDP_L2["Layer 2 (0 sorry): SQLQuantum 5D Speed Gate\nSQLQuantumBandWitness & SQLQuantumPhaseCollisionWitness\nsqlQuantumPhaseCollisionWitness_refutes_bandClosed\nsqlQuantumPhaseCollisionWitness_outer_reach_bound"]
        QDP_L3["Layer 3 (0 sorry): IBM Heron 156-Qubit / 7D TPH Bridge\nHeronQuantumTphCertificate -> WarningExchangeLedger\nheron_certificate_ledger_routing_soundness\nheron_certificate_villarceau_lobe_split"]
        QDP_L4["Layer 4 (0 sorry): Zero-Quantum-Trust Firewall\nBidirectionalFallbackEnvelope\nbidirectional_firewall_band_collision_soundness\nbidirectional_firewall_period_violation_soundness"]
        QDP_L5["Layer 5 (0 sorry): IBMFez156Catcher & Quim156Virtualizer\nfezCatcher_subspace_iff_GoldenMean (<11|psi>=0 <-> GoldenMean)\nfezZeroControlledPrepare_no_double_one\nfezQuim156_vessel_dimensional_identities (12+144=156, 3^6=729)"]
        QDP_L1 --> QDP_L2 --> QDP_L3 --> QDP_L4 --> QDP_L5
    end

    Router["MasterBranchRouter.lean\nproblem1_primary_branch\nproblem1_step_two_and_closed_band_branch\nproblem1_direct_cone_and_predictive_window_branch\nproblem1_all_period_route_g1..g4\nproblem1_via_problem2_progression_bridge\nproblem1_and_problem2_joint_route\nproblem1_via_navier_stokes_particle_route\nproblem1_via_navier_stokes_torus_route\nproblem1_via_prologue_quantum_duality_route"]

    Core --> BC
    Core --> BASlice
    BASlice --> BATail
    BC --> P2Bridge
    BATail --> P2Bridge
    Core --> GP
    Core --> P2Prob
    P2Prob --> NS376
    P2Prob --> WEC
    NS376 --> WEC
    Core --> QDP
    GP --> QDP
    NS376 --> QDP
    WEC --> QDP
    P2Bridge --> Router
    GP --> Router
    WEC --> Router
    QDP --> Router
```

---

## 2. Per-Module Theoretical Rationale & How to Branch Out / In

### Cluster 1: `BranchC_BareSeparator.lean` (`R30-BR-130`)
- **What is already proved with 0 `sorry` in this module**:
  - `branch_c_alternating_triangle_rigidity`: Using `reconLeft_cone_locality`, for any $(d, r)$ with $d + r \le 2 k_0 + 1$, `reconLeft b d r` only reads carrier indices $i < k_0$, where $b(i) = \text{decide}(i \bmod 2 = 1)$. Thus the entire upper-left spacetime triangle is rigidly locked to `alternatingTriangleValue d r`.
  - `branch_c_subdiag_bounded_pinch` & `no_adjacent_ones_of_golden_mean`.
- **Why the remaining step works & how to branch**:
  - At $d + r = 2 k_0 + 2$, the bare separator $b(k_0) = 0, b(k_0+1) = 0, b(k_0+2) = 1$ breaks the alternating continuation (`fault_line_initial_defect`).
  - **Route C-A (`defect_propagation_forces_adjacent_ones`)**: Propagates the fault line outward to `d = M + s` and forces an adjacent `11` in the tail.
  - **Route C-B (`branch_c_route_b_stage_probe_refutation`)**: If forcing `11` in the tail is harder to formalize than forcing a `false` sub-diagonal probe under `GoldenMean b`, switch to `branch_c_exclusion_via_route_b`.
  - **Route C-C (`branch_c_route_c_reduces_to_branch_a`)**: Re-anchors the origin after the separator at $k_0 + 2$ to reduce directly to Branch A.

### Cluster 2: `BranchA_SliceCertificates.lean` ($\Delta \le 11$)
- **What is already proved with 0 `sorry` in this module**:
  - `branch_a_delta_le_4_exclusion` (dispatches $\Delta \le 4$ into individual $\Delta = 0, 1, 2, 3, 4$ lemmas).
  - `slice_certificate_refutes_branch_a` (proves that any valid `SliceCertificateSpec` refutes `BranchACandidateSurvives`).
  - `branch_a_window_5_to_11_exclusion` (dispatches $\Delta \in [5, 11]$ into $\Delta = 5..11$).
- **Leaf obligations**:
  - `delta0..delta4_branch_a_exclusion` and `delta5..delta6_certificate_valid` (backed by `Rule30BitCollapseTransfer173_repaired.lean`).
  - `delta5, delta7, delta8_certificate_valid` (backed by `Rule30Delta{5,7,8}SliceCertificateChecker.lean`).
  - `delta9, delta10, delta11_certificate_valid` (backed by the Wolfram BFS outlines in `delta{9,10,11}_bfs_rows.csv`).

### Cluster 3: `BranchA_TailDescent.lean` (`R30-BR-120`, $\Delta \ge 12$)
- **What is already proved with 0 `sorry` in this module**:
  - `branch_a_zero_prefix_cone_rigidity`: Proves via `reconLeft_cone_locality` that inside $d + r \le 2n + 1$, every Branch A candidate is locked to the all-zero Sierpinski cone `zeroConeValue d r`.
  - `branch_a_all_delta_exclusion_via_route_a2`: Full strong-induction proof showing that if $(\Delta \ge 7) \to (\Delta - 2)$ holds (`branch_a_step_two_descent`), then **even $\Delta = 7..11$ are not needed** — everything reduces to $\Delta \le 6$!
- **Three Pluggable Routes**:
  - **Route A-1**: `branch_a_tail_wavefront_descent` ($\Delta \ge 12 \to \text{canonicalSliceIndex}(\Delta) \in [5, 11]$).
  - **Route A-2**: `branch_a_step_two_descent` ($M = 2n + \Delta = 2(n+1) + (\Delta - 2)$, reducing $\Delta \mapsto \Delta - 2$).
  - **Route A-3**: `branch_a_route_a3_direct_stage_collision` (direct stage collision within $s \le \Delta + 4$ using `branch_a_zero_prefix_cone_rigidity`).

### Cluster 4: `PeriodTwo_SpacetimeBridge.lean` (`R30-BR-140`)
- **What is already proved with 0 `sorry` in this module**:
  - `zeroFirst_preserves_golden_mean`: Zeroing any prefix $k$ of a Golden-Mean sequence preserves `GoldenMean`.
  - `zeroFirst_one_at_zero`: `(zeroFirst 1 a) 0 = false`.
  - `branch_b_zeroFirst_two_reduces_to_branch_a`, `right_col_carrier_subdiag_survives`, `bit0_shielding_preserves_survival`, `period_two_center_dichotomy`, `center_not_eventually_period_two`.
- **Leaf obligations**:
  - Each leaf maps 1-to-1 to a proved theorem in `Rule30PeriodTwo.lean` (`normalize`) and `Rule30BitCollapseTransfer173_repaired.lean` (`Theorems 37, 125, 126, 141, 147, 148`).

### Cluster 5: `GeneralPeriod_Routes.lean` ($P \ge 3$ & All $P > 0$)
- Provides 4 interchangeable routes (`Route G-1` Collision Refinement, `Route G-2` Closed Left Band, `Route G-3` Predictive Left Window, `Route G-4` Origin Boundary Obstruction), each wired to both `center_not_eventually_period_ge_three_via_route_g{1..4}` and `problem1_all_period_route_g{1..4}`.

### Cluster 6: `ProblemTwo_ProbabilityBridge.lean` (`Problem2` $\leftrightarrow$ `Problem1` & Probability Transfer)
- **What is already proved with 0 `sorry` in this module**:
  - `problem2_iff_halfDensity`: `Rule30Prize.Problem2 ↔ HalfDensity center` (`Iff.rfl`).
  - `not_eventually_constant_of_halfDensity`: Any bit sequence satisfying `HalfDensity` cannot be eventually constant (`true` or `false`).
  - `problem1_and_problem2_of_progression_half_density`: If every arithmetic progression `m ↦ center (T + m * P)` ($P > 0$) satisfies `HalfDensity`, then **both `Problem1` and `Problem2` hold**.
  - `exists_periodic_stream_matching_tail` & `problem1_and_problem2_of_periodic_xor_half_density`: If for every globally periodic reference bit-stream `g : Nat → Bool`, the XOR stream `t ↦ xor (g t) (center t)` satisfies `HalfDensity` (`PeriodicXorHalfDensity center`, mirroring `BoundedRemainder.measurePreserving_errors`), then **both `Problem1` and `Problem2` hold simultaneously**.
- **Pluggable Probability / Density Transfer Routes**:
  - **Route P2-A (`center_progression_half_density`)**: Arithmetic-progression half-density on `center`.
  - **Route P2-B (`center_periodic_xor_half_density`)**: Left-permutive periodic XOR comparison half-density on `center`.

### Cluster 7: `NavierStokes_ForcedComputationBridge.lean` (`openai/math` Family 376 & 5D Villarceau Torus)
- **What is already proved with 0 `sorry` in this module**:
  - `problem1_iff_all_period_violation_machines_halt`: `Problem1 ↔ ∀ T P > 0, PeriodViolationHalt center T P`.
  - `problem1_of_openai_particle_detector`: Connects `OAI.BalancedTransport.balanced_three_stack_realization` (`ForcedNavierStokesComputation.lean`, particle at `(4,0,0)` entering `(-1,2)^3`) directly to `Problem1`.
  - `problem1_of_openai_torus_velocity_event`: Connects `OAI.VelocityDetection.main_result` (`NavierStokesVelocity.lean`, vertical velocity $u_3(t,x) > 1/2$ in the strip $1/32 < x_1 < 1/8$ on $\mathbb{T}^3$) directly to `Problem1`.
  - `villarceau_quartic_factorization` & `villarceau_two_circle_split_iff`: Proves the exact algebraic factorization of the bitangent Villarceau quartic torus section into two linked circles (`villarceauCircleMinus * villarceauCirclePlus = villarceauQuarticSection`).
  - `navierStokesTheoremReuseRegistry`: Encodes the 5-point Theorem-Reuse audit records across `ForcedNavierStokesComputation.lean`, `NavierStokesVelocity.lean`, `SolenoidalSheetPrograms.lean`, `navier_stokes_breakdown_R3`/`periodic`, and `VILLARCEAU_SLICING_AND_CLIFFORD_AUDIT_NOTE.md`.
- **Pluggable Fluid-Computation Routes**:
  - **Route NS-1 (`rule30_particle_enters_detector_box`)**: Fixed-particle halting detector witness for `M_R30(T, P)`.
  - **Route NS-2 (`rule30_torus_velocity_strip_event`)**: Toroidal velocity-strip halting detector witness for `M_R30(T, P)`.

### Cluster 8: `WarningExchangeConnector.lean` (Yang-Mills Warning System Port)
- **Proved with 0 `sorry`**:
  - Ports `WarningClass`, `ProofObligation`, `WarningExchangeArtifact`, `ConnectorTopology`, `CrossPath`, `MixtureExpertCompatibilityDerivation`, `GrandUnifiedWarningOutcome`, `WarningExchangeLedger`, and `EndpointWarningExchangeConnector` from `Yang-Mills-Lean-4-Scaffold-Archive/src/WarningExchangeConnector.lean` with grep-discoverable `CONNECTOR_TAG::` tags (`CONNECTOR_TAG::openai-navier-stokes-376`, `CONNECTOR_TAG::villarceau-5d-torus-smoothness`, `CONNECTOR_TAG::prologue-quantum-duality-bridge`, `CONNECTOR_TAG::heron-tph-7d-qiskit`, `CONNECTOR_TAG::sqlquantum-5d-speed-gate`, etc.).
  - Connects `problem1PrimaryEndpointConnector`, `problem2EndpointConnector`, `jointProblem1AndProblem2EndpointConnector`, `navierStokesParticleEndpointConnector`, `navierStokesTorusEndpointConnector`, and `prologueQuantumDualityEndpointConnector` into `MasterBranchRouter.lean`.

### Cluster 9: `QuantumDuality_PrologueBridge.lean` (`vessel-production/Prologue` Quantum-to-Formal Duality)
- **100% Proved with 0 `sorry` (`#print axioms` strictly clean)**:
  - **Layer 1 (VLIW 12-ALU / 6-VALU Slot Architecture $\leftrightarrow$ Rule 30 Step Semantics)**:
    - Formalizes `vliwRule30AluEval (left center right : Bool) : Bool := xor left (or center right)` matching `VLIW_OPTIMIZATION/problem.py` (`SLOT_LIMITS = {"alu": 12, "valu": 6, "load": 2, "store": 2, "flow": 1}`, `VLEN = 8`) and proves `vliwRule30AluEval_eq_r30`, `vliwRule30AluEval_eq_rule`, `vliwRule30AluEval_recover_left_involution`, `vliwRule30AluEval_right_derivative`, `vliw_cycle_gap_factorization` (`1338 - 1303 = 5 * 7`), and `vliw_valu_simd_throughput` (`6 * 8 = 48`).
  - **Layer 2 (SQLQuantum Recursive Bidirectional Speed Gate $\leftrightarrow$ Finite-Band Collision Witnesses)**:
    - Formalizes `SQLQuantumBandWitness W` and `SQLQuantumPhaseCollisionWitness N P W` for widths $W \in \{8, 16, 32, 64, 128\}$ (`sqlQuantumSupportedWidths`) from `QUANTUM_DATA_SPEED_GATE_USE_CASE/sqlquantum_prototype.py` and `sqlquantum_recursive_bidirectional.py`, proving `sqlQuantumBandWitness_implies_bandAgree`, `sqlQuantumBandWitness_soundness`, `sqlQuantumPhaseCollisionWitness_implies_bandCollision`, `sqlQuantumPhaseCollisionWitness_refutes_bandClosed`, `sqlQuantumPhaseCollisionWitness_implies_boundedCollision`, and `sqlQuantumPhaseCollisionWitness_outer_reach_bound` (`W < u`) with **zero quantum hardware trust required**.
  - **Layer 3 (IBM Heron 156-Qubit / 7D TPH Qiskit Bridge $\leftrightarrow$ Villarceau 5D Torus & Warning Exchange)**:
    - Formalizes `HeronQuantumTphCertificate` and `FStopSignal` (`accelerate`, `continueStep`, `halt`) from `ibm-quantum/tph_to_qiskit_bridge.py`, `001_boot/boot_quantum_trigger.py`, and `002_admin_server/quantum_admin_controller.py`, proving `heron_certificate_ledger_routing_soundness`, `heron_certificate_villarceau_lobe_split`, and `canonicalHeron156Certificate_on_villarceau_section`.
  - **Layer 4 (Zero-Quantum-Trust Classical Soundness Firewall & Bidirectional Signal Fallback)**:
    - Formalizes `BidirectionalFallbackEnvelope` over `SQLQuantumSignalType` (`update`, `fault`, `crash`, `heal`) and proves `bidirectional_firewall_band_collision_soundness`, `bidirectional_firewall_period_violation_soundness`, and `bidirectional_firewall_collision_refinement_soundness`.
  - **Layer 5 (`IBMFez156Catcher` & `Quim156Virtualizer` Golden Mean Invariant Engine, `<11|psi> = 0 <-> GoldenMean`)**:
    - Formalizes `Fez156QutritDualRailSpec` and `Quim156VirtualizerSpec` from `vessel-production/backend/internal/neural/ibm_fez_156_catcher.py` and `quim_156_virtualizer.py`.
    - Proves `fezZeroControlledPrepare_no_double_one`, `dualRailQutritBasis_no_double_one`, `fezZeroControlledPrepare_iff_goldenMean_pair`, `fezCatcher_subspace_iff_GoldenMean` (showing that the 0-controlled Givens rotation `X(q0); CRY(theta2, q0, q1); X(q0)` enforces `<11|psi> = 0` iff `CorePredicates.GoldenMean u` holds, with **0 axioms**), and `fezQuim156_vessel_dimensional_identities` (`12 + 144 = 156`, `3^6 = 729`, `6 * 26 = 156`, `2 * 64 * 64 = 8192`, `2 * 77 + 1 <= 156`).
  - Cross-checked by [`prologue_to_lean_witness_bridge.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/prologue_to_lean_witness_bridge.py).
