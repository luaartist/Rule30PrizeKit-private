# Rule 30 Problem 1 — Master Research Priorities, Checklist & Roadmap

**Source Guidance:** Peer-Review Mathematical Audit of Commit `35227f1` (`chair-ladder-2026-10-23`)  
**Scope:** Bounded Option A Sprint ($\Delta \in \{21 \dots 24\}$, then $\{25 \dots 28\}$), Option B Structural Termination & Sufficient-State Track (Main Mathematical Track), Option C Exceptional Congruence Families in Branch C ($k_0 \equiv 3 \pmod 7$ for $M = 2k_0 + 2$, $k_0 \equiv 6 \pmod 7$ for $M = 2k_0 + 4$), and Diagnostic Correction for `stepTwoShiftedCarrier_base_stages_0_and_1`.

---

## 0. Master Actionable Checklist & Roadmap Status

### Phase 1 — Immediate Diagnostic & Handoff Correction
- [x] **1.1 Correct the Step-4 Descent Obstruction Diagnosis**:
  Replace any claim that *"the helper [`stepTwoShiftedCarrier_base_stages_0_and_1`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean) cannot be proved as stated"* with the exact distinction between:
  - **Refuted local 2-stage implication**: $\operatorname{SurvivesThroughStage1}(b) \not\Longrightarrow \operatorname{BaseStagesHold}(Tb)$ (refuted by finite prefixes at $(n, \Delta) = (2, 13)$).
  - **Unresolved full-survival helper**: $\operatorname{BranchACandidateSurvives}(b, n, \Delta) \Longrightarrow \operatorname{BaseStagesHold}(Tb, n, \Delta)$ (assumes infinite survival across all stages $s \ge 0$; at $(n, \Delta) = (2, 13)$, [`delta13_canonical_n2_exclusion`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean) already proves no infinite survivor exists, making the implication vacuously true at $(2, 13)$).
- [x] **1.2 Formalize Canonical-Index Invariance of Step-Four Descent (`0 sorryAx`)**:
  Prove in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean) that $(n, \Delta) \mapsto (n + 1, \Delta - 4)$ preserves the canonical index $D = \Delta + 4(n - 2)$ (`step_four_preserves_canonical_index`), and prove that `stepTwoShiftedCarrier_base_stages_0_and_1` holds for every $(n, \Delta)$ whose canonical index $D = \Delta + 4(n - 2)$ is excluded at $n = 2$ (`stepTwoShiftedCarrier_base_stages_of_canonical_n2_exclusion`).

### Phase 2 — Track A: Bounded Canonical Slice Certification ($\Delta = 21 \dots 24$, then $25 \dots 28$)
- [x] **2.1 Batch 1 Canonical Exclusions ($D = \Delta \in \{21, 22, 23, 24\}$ at $n = 2$, `0 sorryAx`)**:
  - Formalize `seedVec12` ($m_0 = 12$, 8 free bits `b 4 .. b 11`, 55 GM seeds) and `seedVec13` ($m_0 = 13$, 9 free bits `b 4 .. b 12`, 89 GM seeds).
  - Prove `delta21_canonical_n2_exclusion` & `branch_a_invariant_21_exclusion` ($M = 25, m_0 = 12$, 55 GM seeds, eliminated by stage $s \le 7$, fuel $k = 8$).
  - Prove `delta22_canonical_n2_exclusion` & `branch_a_invariant_22_exclusion` ($M = 26, m_0 = 12$, 55 GM seeds, eliminated by stage $s \le 5$, fuel $k = 6$).
  - Prove `delta23_canonical_n2_exclusion` & `branch_a_invariant_23_exclusion` ($M = 27, m_0 = 13$, 89 GM seeds, eliminated by stage $s \le 4$, fuel $k = 5$).
  - Prove `delta24_canonical_n2_exclusion` & `branch_a_invariant_24_exclusion` ($M = 28, m_0 = 13$, 89 GM seeds, eliminated by stage $s \le 4$, fuel $k = 5$).
  - Prove contiguous window theorems `branch_a_canonical_n2_window_12_to_24_exclusion`, `branch_a_invariant_window_12_to_24_exclusion`, `branch_a_canonical_n2_window_0_to_24_exclusion`, and `branch_a_invariant_window_0_to_24_exclusion` (`0 sorryAx`), and audit with `#print axioms`.
- [x] **2.2 Retain Complete Failure-Channel & First-Failure Evidence for Option B**:
  - Record per-slice seed counts, exact first-failure stage histograms, contradiction channel breakdown (`GM_11` vs `Other_Probe`), and sufficient checker fuel $k$ across $\Delta \in [12, 28]$ in [`verify_forced_continuation_checker.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scripts/verify_forced_continuation_checker.py).
- [x] **2.3 Batch 2 Assessment & Telemetry ($D = \Delta \in \{25, 26, 27, 28\}$)**:
  - Verify $\Delta \in \{25, 26, 27, 28\}$ in [`verify_forced_continuation_checker.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scripts/verify_forced_continuation_checker.py) (`144, 144, 233, 233` GM seeds, eliminated by stages `6, 5, 5, 7`, fuels `7, 6, 6, 8`), and measure Batch 1 kernel build time (`BranchA_TailDescent` builds in ~112s with `0` errors).

### Phase 3 — Track B (Main Mathematical Track): Structural Termination & Sufficient-State Theory
- [x] **3.1 Formalize Quantifier Separation & Reduction to Pointwise Termination (`0 sorryAx`)**:
  Explicitly separate the three quantifier levels in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean):
  1. **Pointwise Seed Termination** (`PointwiseForcedRefutation`): $\forall D\ \forall b\ \exists k,\ \operatorname{Refutes}(D, b, k)$
  2. **Parameter-Dependent Bound** (`ParamBoundForcedRefutation`): $\forall D\ \exists K(D)\ \forall b,\ \operatorname{Refutes}(D, b, K(D))$
  3. **Universal Constant Bound** (`ConstantBoundForcedRefutation`): $\exists K\ \forall D\ \forall b,\ \operatorname{Refutes}(D, b, K)$
  Prove (`0 sorryAx`) in `branch_a_all_excluded_of_pointwise_forced_refutation` and `branch_a_all_excluded_of_param_bound_forced_refutation` that even **Level (1)** and **Level (2)** suffice via `forcedContRefutes_sound` and `branch_a_reduces_to_canonical_n2` to exclude all Branch A candidates across all $(n, \Delta)$.
- [x] **3.2 Prove Sufficient-State Abstraction Theorem (`0 sorryAx`)**:
  Formalize the anti-diagonal state abstraction `SameAntidiagState m a b` ($\alpha_s(b) = (b(m-1), V_{2m}, V_{2m+1})$ where $V_k(d) = \operatorname{reconLeft}\ b\ d\ (k - d)$) and prove (`0 sorryAx`) in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean) via `reconLeft_antidiag_succ_congr`, `antidiag_state_sufficiency_forced_bit`, and `antidiag_state_sufficiency_step`:
  $$\alpha_s(a) = \alpha_s(b) \implies \text{matching forced bit } a(m) = b(m),\ \text{matching stage-}s\text{ probe/GM decisions, and } \alpha_{s+1}(a) = \alpha_{s+1}(b).$$
- [x] **3.3 Failure-Channel & Stage Histogram Classification**:
  Generate complete failure-channel telemetry (`GM_11` vs `Other_Probe`) and stage histograms across $D \in [12, 28]$ in [`verify_forced_continuation_checker.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scripts/verify_forced_continuation_checker.py) without assuming global affinity of `reconLeft`.

### Phase 4 — Track C: Independent Branch C Exceptional Congruence Families
- [x] **4.1 Audit & State Exact Residual Theorems (`ErrorConnector_Section2_BareSeparator.lean`)**:
  - Residual Family 1 ($\Delta_C = 2, M = 2k_0 + 2$): $(2k_0 + 2) \equiv 1 \pmod 7 \iff k_0 \equiv 3 \pmod 7$ (with $k_0 \ge 4$ even $\iff k_0 \equiv 10 \pmod{14}$).
  - Residual Family 2 ($\Delta_C = 4, M = 2k_0 + 4$): $(2k_0 + 4) \equiv 2 \pmod 7 \iff k_0 \equiv 6 \pmod 7$ (with $k_0 \ge 4$ even $\iff k_0 \equiv 6 \pmod{14}$).
- [x] **4.2 Prove Zero-Free-Seed Uniqueness & Infinite Exceptional Sub-Family Exclusions in Branch C (`0 sorryAx`)**:
  - Prove in [`ErrorConnector_Section2_BareSeparator.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section2_BareSeparator.lean) that for all $\Delta_C \in \{1, 2, 3, 4, 5\}$ ($M = 2k_0 + \Delta_C$), since $m_0 = \lfloor (M - 1) / 2 \rfloor \le k_0 + 2$ and `BranchCSurvives b M k0` fixes all bits $i < k_0 + 2$, **every Branch C candidate has 0 free seed bits** and at most one unique infinite continuation (`branch_c_unique_tail_of_le_five`, `0 sorryAx`).
  - Formalize the closed-form diagonal-5 wave `diag5Wave d r` along $d + r = 2k_0 + 5$ (`diag5Wave_eq_reconLeft`, `0 sorryAx`) and prove its exact depth-28 anti-periodicity `diag5Wave (d + 28) r = !diag5Wave d r` (`diag5Wave_depth_add_28`, `0 sorryAx`) and depth-56 periodicity (`diag5Wave_depth_add_56`, `0 sorryAx`).
  - Prove unconditional exclusions for the infinite exceptional sub-families $k_0 \equiv 6 \pmod{28}$ at $M = 2k_0 + 4$ (`branch_c_delta4_mod28_6_exclusion`, `branch_c_delta4_non_mod28_20_exclusion`, excluding $13/14$ of all even $k_0$ at $M = 2k_0 + 4$ with `0 sorryAx`) and $k_0 \equiv 24 \pmod{28}$ at $M = 2k_0 + 2$ (`branch_c_delta2_mod28_24_exclusion`, `branch_c_delta2_non_mod28_10_exclusion`, excluding $13/14$ of all even $k_0$ at $M = 2k_0 + 2$ with `0 sorryAx`).

### Phase 5 — Post-`4de3ad2` Peer-Review Priorities: Complete $\Delta_C = 2$ Closure, State Compression, $\Delta_C = 4$ Mod-112 Hierarchy & Selected-Strategy Witness Reduction
- [x] **5.1 Priority 1 — Complete Unconditional Closure of Branch C's $\Delta_C = 2$ ($M = 2k_0 + 2$) Across ALL $k_0 : \text{Nat}$ (`0 sorryAx`)**:
  - Formalize the 5-bit post-fault wavefront transducer `PostFaultState`, `postFaultInit`, `postFaultStep`, `postFaultVec` in [`ErrorConnector_Section2_BareSeparator.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section2_BareSeparator.lean), tracking `reconLeft b (t + m) r` for $m \in \{1 \dots 5\}$ along $t + r = 2k_0 + 4$.
  - Prove `postFaultVec_eq_reconLeft`, `postFaultVec_row_add_four`, `postFaultVec_add_224` (exact period $224 = 8 \times 28$ in $t$ for all $t \ge 0$), and `postFaultVec_mod_224_four` (`0 sorryAx`).
  - Prove `branch_c_delta2_mod28_10_exclusion` (refuting all 4 mod-112 subclasses $k_0 \bmod 112 \in \{10, 38, 66, 94\}$ of $k_0 \equiv 10 \pmod{28}$ at stages $s \in \{2, 3\}$) and combine with `branch_c_delta2_non_mod28_10_exclusion` to prove **`branch_c_delta2_complete_exclusion : ∀ b k0, ¬ BranchCSurvives b (2 * k0 + 2) k0`** (`0 sorryAx`).
- [x] **5.2 Priority 2 — Branch A State Compression & Well-Founded Decreasing-Measure Termination (`0 sorryAx`)**:
  - Prove `reconLeft_antidiag_bounded_cone_congr` in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean): shows that evaluating `reconLeft` on anti-diagonal $k + 2$ at rows $r \ge r_0$ (depth $d \le k + 2 - r_0$) depends only on rows $r' \ge r_0$ of anti-diagonals $k$ and $k + 1$ (so stage-$s$ probes at $r_0 = s$ depend only on the top $M + 1$ cells $d \le M + 1$).
  - Formalize `forcedNextBit`, `forcedStepCarrier`, `forcedStageRefutes`, `forcedContRefutes_step_eq`, `forcedContRefutes_of_decreasing_measure`, `pointwise_of_decreasing_measure`, `branch_a_all_excluded_of_decreasing_measure`, and `paramBound_of_bounded_measure` (`0 sorryAx`), reducing Branch A termination to any strictly decreasing stage measure $\mu(D, s, f)$.
- [x] **5.3 Priority 3 — Branch C's $\Delta_C = 4$ ($M = 2k_0 + 4$) 2-Adic Refinement Hierarchy Through Mod 112 (`0 sorryAx`)**:
  - Prove `branch_c_delta4_mod56_48_exclusion` ($k_0 \equiv 48 \pmod{56}$ refuted at stage $s = 1$) and `branch_c_delta4_non_mod56_20_exclusion` ($27/28$ of even $k_0$ excluded, `0 sorryAx`).
  - Prove `branch_c_delta4_mod112_76_exclusion` ($k_0 \equiv 76 \pmod{112}$ refuted within stage $s \le 2$) and `branch_c_delta4_non_mod112_20_exclusion` (**$55/56$ of all even $k_0$, i.e. $k_0 \not\equiv 20 \pmod{112}$, unconditionally excluded at $M = 2k_0 + 4$ with `0 sorryAx`**).
- [x] **5.4 Priority 4 — Selected General-Period Witness-Existence Reduction & Endpoint Axiom Audits (`0 sorryAx`)**:
  - Formalize `SubconeContinuationOrDiscrepancyWitness T P` and prove `center_not_eventually_period_ge_three_of_subcone_witness` (`0 sorryAx`) in [`ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean).
  - Prove `problem1_of_selected_strategy_obligations` and `problem1_of_param_bound_selected_strategy` (`0 sorryAx`) in [`MasterBranchRouter.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/MasterBranchRouter.lean), and add explicit `#print axioms` checks distinguishing conditional assembly theorems (`0 sorryAx`) from concrete open-leaf routes (`problem1_primary_branch`).
- [x] **5.5 Scope & Scorecard Discipline**:
  - Maintain strict separation between the **3 principal open obligation groups on the selected strategy** (Branch A universal termination beyond $D \le 24$, Branch C general $M - 2k_0$ beyond $\Delta_C \in \{1, 2, 4\}$ and partial $\Delta_C = 3$, and General Period $P \ge 3$ witness existence `SubconeContinuationOrDiscrepancyWitness T P`) and the additional admitted alternative-route lemmas in `BranchA_TailDescent.lean`, `BranchC_BareSeparator.lean`, and `GeneralPeriod_Routes.lean`. Do not use unsupported numerical completion percentages.

### Phase 6 — Post-`a48568f` Peer-Review Deliverables: Reachable-State Invariants, Stage-Free Executable Transition System & Exported Ranking Certificate, and Complete $\Delta_C = 4$ Closure
- [x] **6.1 Deliverable 1 — Admissible Reachable Branch A States & Invariant-Restricted Decreasing-Measure Termination (`0 sorryAx`)**:
  - Formalize `AdmissibleCanonicalSeed D f0` and the inductive reachability predicate `ReachableBranchAState D s f` (`init`, `step`) in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean), and prove invariant preservation `reachableBranchAState_preserved` (`0 sorryAx`).
  - Prove `forcedContRefutes_of_invariant_decreasing_measure`, `pointwise_of_invariant_decreasing_measure`, `branch_a_all_excluded_of_invariant_decreasing_measure`, `pointwise_of_reachable_decreasing_measure`, `branch_a_all_excluded_of_reachable_decreasing_measure`, and `paramBound_of_reachable_bounded_measure` (`0 sorryAx`), restricting the ranking decrease requirement $\mu_D(s+1, f') < \mu_D(s, f)$ to states satisfying a supporting invariant $I_D(s, f)$ (such as `ReachableBranchAState D s f`).
  - Explicitly note the qualification on `longestSafePath_exact_unit_dissipation`: it proves exact unit dissipation of the horizon-indexed safe-path function **under an existing finite-refutation hypothesis `hRef`**; constructing a universal Branch A ranking certificate across all $D$ remains open.
- [x] **6.2 Deliverables 2 & 3 — Stage-Free Executable Anti-Diagonal Transition System, Correspondence Theorem & Exported Finite Ranking Certificate (`0 sorryAx`)**:
  - Formalize the stage-free state `AntidiagState` (`prevBit`, `diagEven`, `diagOdd` — containing **no** explicit stage coordinate $s$ or alignment integer $M$), the XOR-OR cascade `antidiagCascadeAux`, `buildEvenAntidiag` (supplying the $d=0$ boundary `true` and $d=1$ boundary `!bm`), `buildOddAntidiag` (supplying $d=0$ `false` and $d=1$ `true`), `antidiagPureStep`, and `antidiagPureRefutes` in [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean).
  - Prove the correspondence theorem `antidiagCascadeAux_eq_extractAntidiagSegment` (`0 sorryAx`) relating `antidiagCascadeAux` directly to `reconLeft` segments `extractAntidiagSegment`.
  - Document why the active anti-diagonal slice grows by $+1$ cell per stage without an explicit $s$ coordinate: each stage adds $2$ cells at $d \in \{0, 1\}$ (since the left boundary injection row $r_{\text{in}} = 2m + 1$ advances by $+2$) and drops $1$ cell at the bottom (`dropLast`, since the right probe row $r_{\text{probe}} = s$ advances by $+1$).
  - Formalize `checkAntidiagRankingCert` and `antidiagPureRefutes_of_invariant_measure` (`0 sorryAx`), export the 9-state stage-free finite ranking certificate `delta12RankingCert` for $\Delta = 12$, and kernel-verify seed coverage, transition closure, and exact Discrete Lyapunov unit dissipation `(I - M_12) V = 1_safe` in `delta12_exported_ranking_cert_valid` (`0 sorryAx`).
  - Update [`scripts/extract_lyapunov_ranking_and_transfer_matrix.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scripts/extract_lyapunov_ranking_and_transfer_matrix.py) to use `pure_step`, explicitly multiply matrix powers $(M_\Delta)^k = 0$ ($k \le 10$ across $\Delta \in [12, 28]$, $k \le 8$ across $\Delta \in [18, 28]$), verify both $(I - M_\Delta)v = \mathbf{1}_{\text{safe}}$ and $P - M_\Delta P M_\Delta^T = I$, and retain the output in [`scratch/lyapunov_transfer_matrix_certificates.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/lyapunov_transfer_matrix_certificates.json).
- [x] **6.3 Deliverable 4 — Complete Unconditional Closure of Branch C's $\Delta_C = 4$ ($M = 2k_0 + 4$) Across ALL $k_0 : \text{Nat}$ (`0 sorryAx`) & Open Alignment Tracking**:
  - Prove `branch_c_delta4_mod112_20_forces_b2_b3` ($b(k_0+2)=\text{true}, b(k_0+3)=\text{false}$ forced at stage $s=1$ for $k_0 \equiv 20 \pmod{112}$, `0 sorryAx`).
  - Formalize the 9-diagonal post-fault transducer `PostFaultState9`, `postFaultInit9`, `postFaultStep9`, `postFaultVec9`, prove `postFaultVec9_eq_reconLeft` and period-896 property `postFaultVec9_add_896` (`0 sorryAx`), and prove `branch_c_delta4_mod112_20_exclusion` + **`branch_c_delta4_complete_exclusion : ∀ b k0, ¬ BranchCSurvives b (2 * k0 + 4) k0`** (`0 sorryAx`).
  - Track remaining open Branch C alignments: $\Delta_C = 3$ ($M = 2k_0 + 3$, $k_0 \equiv 5 \pmod 7$ open) and general $\Delta_C \ge 5$ ($M \ge 2k_0 + 5$) remain open.
- [x] **6.4 Deliverable 5 — Conditional Endpoint Refinement (`0 sorryAx`)**:
  - Keep `SubconeContinuationOrDiscrepancyWitness` and `center_not_eventually_period_ge_three_of_subcone_witness` unchanged in [`ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean), and add `problem1_of_reachable_selected_strategy_obligations` (`0 sorryAx`) in [`MasterBranchRouter.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/MasterBranchRouter.lean) requiring the Branch A decreasing measure only on `ReachableBranchAState D s f`.

---

## 1. Executive Guidance Summary

Prioritize a bounded **Option A** sprint for canonical $\Delta = 21, \dots, 24$, but make **Option B** the main mathematical research track. Before dispatching either, correct the diagnosis of [`stepTwoShiftedCarrier_base_stages_0_and_1`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean): the finite-prefix experiment does not establish that the admitted base-stage theorem is false, because that theorem assumes survival at every stage—not merely stages $0$ and $1$. The committed declaration explicitly contains that stronger hypothesis.

There is substantial usable structure here. The strongest next move is to turn the existing checker and uniqueness theorem into a precise research program, rather than choosing between "more slices" and an unspecified search for an invariant.

---

## 2. What the Source Establishes (Commit `35227f1`)

At commit `35227f1`, [`BranchA_TailDescent.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/BranchA_TailDescent.lean) contains:
1. The even-antidiagonal top-bit forcing theorem (`reconLeft_even_antidiag_top_bit_xor`, `reconLeft_even_antidiag_forces_top_bit`).
2. Infinite-tail uniqueness from a finite seed (`subDiagSurvives_unique_tail_of_seed_eq`, `branch_a_unique_tail_of_seed_eq`).
3. A soundness proof for `forcedContRefutes` (`forcedContRefutes_sound`).
4. Canonical exclusions through $\Delta = 20$ (`branch_a_canonical_n2_window_12_to_20_exclusion`).
5. The reduction from arbitrary onset $n$ to canonical onset $n = 2$ (`branch_a_reduces_to_canonical_n2`).

The same file still contains admitted obligations for the proposed mod-7 descent, the step-four base stages (`stepTwoShiftedCarrier_base_stages_0_and_1`), and the direct wavefront collision route; consequently, the universal dispatch theorems must not be confused with the independently proved finite-window declarations.

---

## 3. Correcting the Obstruction Claim for Step-Four Descent

The distinction between a failed local preservation rule and a false theorem under infinite survival matters enormously:
* **Admitted Helper Statement**:
  $$\operatorname{BranchACandidateSurvives}(b, n, \Delta) \implies \operatorname{BaseStagesHold}(Tb, n, \Delta),$$
  where $T$ is `stepTwoShiftedCarrier`; its hypothesis includes the entire predicate `SubDiagSurvives`, not just a finite initial segment.
* **What the Finite-Prefix Experiment Shows**:
  $$\operatorname{SurvivesThroughStage1}(b) \quad \text{and} \quad \neg \operatorname{BaseStagesHold}(Tb).$$
  That refutes a proposed implication from two-stage survival to transformed base-stage survival. It does **not** refute the committed implication from infinite survival.
* **Why $(n, \Delta) = (2, 13)$ Cannot Refute the Full-Survival Helper**:
  The same committed file already contains `delta13_canonical_n2_exclusion`, which proves that no carrier satisfies the helper's full survival hypothesis at $(2, 13)$. Thus, at that slice, the helper's conclusion holds vacuously by contradiction from the existing exclusion.
* **Defensible Diagnosis**:
  > *The carrier does not preserve the required base probes from the tested finite survival information. Its exact stage-shift identity does not supply those probes. The experiment does not establish that the full-survival helper is false.*

### Why Descent Remains Difficult: Canonical Index Invariance
The stage-shift identity
$$\operatorname{subDiag}(Tb, M', j, s + 2) = \operatorname{subDiag}(b, M' + 2, j, s)$$
proves that old survival supplies transformed survival starting at stage $2$ (`stepTwoShiftedCarrier_survives_all_stages_ge_two`), but supplies nothing directly for stages $0$ and $1$.

Moreover, for the canonical index $D = \Delta + 4(n - 2)$, the step-four transformation $(n, \Delta) \mapsto (n + 1, \Delta - 4)$ satisfies:
$$(\Delta - 4) + 4((n + 1) - 2) = \Delta + 4(n - 2) = D.$$
Thus this route decreases $\Delta$, but **preserves the canonical index $D$**: it moves within the same canonical family, making the missing boundary argument a backward-extension compatibility condition that is potentially goal-equivalent to excluding canonical family $D$.

---

## 4. Comparison of the Three Research Tracks

| Path | What it can deliver | Main limitation | Recommended role |
| :--- | :--- | :--- | :--- |
| **A: Extend slices** | Additional explicit, kernel-checkable exclusions | Finite coverage does not establish a universal mechanism | **Bounded near-term sprint** ($\Delta = 21 \dots 24$, then $25 \dots 28$) |
| **B: Structural termination** | A theorem covering arbitrary canonical indices | Requires a new argument beyond deterministic continuation | **Main mathematical track** |
| **C: Residual families** | Potentially independent Branch C progress | Remaining congruence families exhibit 2-adic period doubling across post-fault diagonals | **Separate, theorem-scoped track** |

---

## 5. Track A Guidelines: Bounded Canonical Sprint

For canonical onset $n = 2$, the checker starts from
$$M = D + 4, \qquad m_0 = \left\lfloor \frac{D + 3}{2} \right\rfloor,$$
with fixed prefix $b(0 \dots 3) = (0, 0, 1, 0)$ and free seed bits $b(4 \dots m_0 - 1)$:

| Canonical $D$ | Alignment $M$ | Initial Index $m_0$ | Free Seed Bits | Golden Mean Seeds | Eliminated by Stage | Sufficient Fuel $k$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $21$ | $25$ | $12$ | $8$ | $55$ | $s \le 7$ | $8$ |
| $22$ | $26$ | $12$ | $8$ | $55$ | $s \le 5$ | $6$ |
| $23$ | $27$ | $13$ | $9$ | $89$ | $s \le 4$ | $5$ |
| $24$ | $28$ | $13$ | $9$ | $89$ | $s \le 4$ | $5$ |
| $25$ | $29$ | $14$ | $10$ | $144$ | $s \le 6$ | $7$ |
| $26$ | $30$ | $14$ | $10$ | $144$ | $s \le 5$ | $6$ |
| $27$ | $31$ | $15$ | $11$ | $233$ | $s \le 5$ | $6$ |
| $28$ | $32$ | $15$ | $11$ | $233$ | $s \le 7$ | $8$ |

* **Coordinate Honesty Rule**: Extending canonical coverage at $n = 2$ to $D \le 24$ (or $D \le 28$) excludes all pairs $(n, \Delta)$ whose **normalized canonical index** $D = \Delta + 4(n - 2)$ satisfies $D \le 24$ (or $D \le 28$). Do not conflate the normalized index bound $D \le K$ with the unnormalized slice bound $\Delta \le K$ for arbitrary $n > 2$.

---

## 6. Track B Guidelines: Structural Termination & Sufficient State

1. **Fundamental Question**:
   > *What property of every admissible canonical seed forces its unique continuation to violate either Golden Mean or the remaining survival probe?*
2. **Quantifier Separation**:
   - **(1) Pointwise Termination**: $\forall D\ \forall u\ \exists k,\ \operatorname{Refutes}(D, u, k)$
   - **(2) Parameter-Dependent Bound**: $\forall D\ \exists K(D)\ \forall u,\ \operatorname{Refutes}(D, u, K(D))$
   - **(3) Universal Constant Bound**: $\exists K\ \forall D\ \forall u,\ \operatorname{Refutes}(D, u, K)$
   Note that by `forcedContRefutes_sound`, even **(1)** or **(2)** is 100% sufficient to close Branch A for all $(n, \Delta)$; a constant 7-stage bound is not required.
3. **Failure-Channel Telemetry**:
   Separate and record the two contradiction channels at each stage $s$:
   - **Channel 1 (`GM_11`)**: $b(m - 1) \land b_{\text{forced}}(m) = \text{true}$ (forced bit creates forbidden `11`).
   - **Channel 2 (`Other_Probe`)**: The non-forcing probe at stage $s$ ($j = 1$ for even $M$, $j = 0$ for odd $M$) evaluates to `false`.
4. **Sufficient-State Milestone**:
   Prove that the stage-$s$ state abstraction $\alpha_s(b) = (b(m-1), V_{2m}, V_{2m+1})$ (where $V_k(d) = \operatorname{reconLeft}\ b\ d\ (k - d)$) satisfies:
   $$\alpha_s(a) = \alpha_s(b) \implies \text{matching next forced bit, matching stage-}s\text{ refutation decision, and } \alpha_{s+1}(a) = \alpha_{s+1}(b).$$
5. **Avoid the Linearity Leap**:
   `reconLeft_even_antidiag_top_bit_xor` proves that the **newest** bit $b(m)$ on even anti-diagonal $d + r = 2m + 2$ enters linearly via XOR. It does **not** make `reconLeft` globally affine in earlier seed bits $b(4 \dots m - 1)$ (which pass through `||` gates in `recoverLeftBit`).

---

## 7. Track C Guidelines: Branch C Exceptional Congruence Families

1. **Exact Arithmetic Reduction of Residual Congruence Families**:
   - For $\Delta_C = 2$ ($M = 2k_0 + 2$, $k_0 \ge 4$ even):
     $$(2k_0 + 2) \equiv 1 \pmod 7 \iff k_0 \equiv 3 \pmod 7 \iff k_0 \equiv 10 \pmod{14}.$$
   - For $\Delta_C = 4$ ($M = 2k_0 + 4$, $k_0 \ge 4$ even):
     $$(2k_0 + 4) \equiv 2 \pmod 7 \iff k_0 \equiv 6 \pmod 7 \iff k_0 \equiv 6 \pmod{14}.$$
2. **Zero-Free-Seed Uniqueness & 2-Adic Period Doubling**:
   - Because `BranchCSurvives b M k0` fixes all bits $i < k_0 + 2$, and $m_0 = \lfloor (M - 1) / 2 \rfloor \le k_0 + 2$ for all $\Delta_C \le 5$, there are **zero free seed bits** in Branch C for $\Delta_C \in \{1, 2, 3, 4, 5\}$.
   - Each post-fault diagonal $d + r = 2k_0 + 4 + m$ accumulates an XOR along the diagonal over the previous two diagonals, doubling the period in $d$ from $28$ (on the fault line $d + r = 2k_0 + 4$) to $56$ (on $d + r = 2k_0 + 5$, i.e. period $28$ in $k_0$), $112$ (on $d + r = 2k_0 + 6$, period $56$ in $k_0$), etc.
   - Consequently:
     - For $\Delta_C = 2, k_0 \equiv 10 \pmod{14}$: every member is refuted by stage $s \le 3$ according to $k_0 \bmod 56 \in \{10, 24, 38, 52\}$ ($24, 52 \mapsto s = 1$; $10 \mapsto s = 2$; $38 \mapsto s = 3$).
     - For $\Delta_C = 4, k_0 \equiv 6 \pmod{14}$: subfamilies split 2-adically ($k_0 \equiv 6, 34 \pmod{56}$ refuted at $s = 0$; $k_0 \equiv 48 \pmod{56}$ refuted at $s = 1$; $k_0 \equiv 20 \pmod{56}$ splits mod $112, 224, \dots$).
