# Master Multi-Track Dispatch & Integration Roadmap (2026-11-04)

## 1. Purpose & Big-Picture Synthesis Architecture

Instead of forcing a single sequential track or a multiple-choice bottleneck, this document connects **five self-contained scratch workstreams**—each populated with its ingested datasets from `C:\Users\walla\Downloads\physics`, a kernel-verified starter Lean 4 module (`0 sorryAx`, `0 Classical.choice`), an executable Python probe, and a step-by-step `PLAN.md`—so an assistant can execute each folder **to the letter** in isolation, after which their certified outputs recombine into the larger closure map across **Problem 1 (`CQ01` / `CQ01Empty` / General Period $P$)** and **Problem 2 (Center Column Equal Frequencies)**.

```mermaid
flowchart TD
    subgraph Problem1_Period2["Problem 1: Period-2 Sideways & CQ01Empty"]
        WS1["Workstream 1: sideways_reset_words_20261104_v1<br/>Universal Reset Words (010, 0100, 0101) & 2-Row Cascade (010101)"]
        WS2["Workstream 2: finite_band_trapezoid_sync_20261104_v1<br/>Trapezoid Sync (1 + 29*T_lo <= k <= T_hi + 1) & Post-Sync Affine Pivot"]
    end

    subgraph Problem1_GeneralP["Problem 1: General Period P >= 3 & Branch A"]
        WS3["Workstream 3: center_wire_and_gate_closure_20261104_v1<br/>Zero-sorry CenterWire Triangle + 2^w Word-Level Gate Fiber (T4)"]
        WS4["Workstream 4: t2_survivor_diagnostics_20261104_v1<br/>T2 Survivor Weak-Link Diagnostics (P=3..8) & Antidiagonal Suffix Certs"]
    end

    subgraph Problem2_Frequency["Problem 2: Center Column Cancellation & 729/728 Structure"]
        WS5["Workstream 5: center_frequency_and_729_orbit_20261104_v1<br/>Scale Residual E_n = D_{n+1} - 4D_n, gcd(389,728)=1, 729=1+728 Dichotomy"]
    end

    WS1 -->|"4-step local reset replaces 29-step periodic window"| WS2
    WS3 -->|"Triangle parity & 2^w gate fiber feed T2 classifier"| WS4
    WS2 -->|"Separates periodic control 389/728 from actual orbit"| WS5
```

---

## 2. Mandatory Epistemological & Verification Protocol for All Workstreams

Every assistant run across all five scratch directories **must** obey four non-negotiable rules:

1. **Four-Status Claim Classification**: Every theorem, candidate invariant, or experimental test must be explicitly labeled with one of:
   - `PROVED`: Kernel-verified in Lean 4 with `0 sorryAx` and `0 Classical.choice` (depending at most on `[propext, Quot.sound]`).
   - `REFUTED BY AN EXPLICIT WITNESS`: Disproved by a concrete finite counterexample (with exact parameters/depths certified by `decide` or saved in JSON/CSV).
   - `OPEN AFTER THIS ATTEMPT`: Formally stated and computationally probed, with the exact remaining mathematical obstacle isolated.
   - `BROKEN FORMALIZATION`: Any declaration with a type mismatch, vacuous hypothesis, or unclosed `sorry` (must be repaired or retracted, never counted as progress).
2. **Pre-Implementation Redundancy Check**: Before claiming any lemma is new, `#check` the existing package modules (`Rule30ZeroBoundary.lean`, `Rule30ZeroBoundaryStripe.lean`, `Rule30PeriodTwoSideways.lean`, `Rule30DrivenLeft.lean`, `Rule30MaskedJen.lean`). In particular:
   - Prefix diagonal XOR propagation is already [`Rule30ZeroBoundary.recon_aff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L593-L611); only the **post-synchronization affine pivot** (`recon_aff_after_pair_agree`) is new.
   - Forward-time ZBL odd-stripe absorption is already [`Rule30ZeroBoundaryStripe.stripe_absorb`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryStripe.lean); only the **sideways `recon` driver reset words** (`010`, `0100`, `0101`, `010101`) are new.
3. **64 GB Modal Cloud Verification (Zero Local RAM Spikes)**:
   All Lean 4 verification runs must execute on the pre-baked 64 GB RAM / 16 vCPU Modal container via [`scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py), which streams live `[STDOUT]`/`[STDERR]` and 5-second `[Modal Heartbeat]` lines and enforces a hard `240s`/`300s` timeout ceiling.
4. **No Overclaiming Across Control vs. Actual Trajectories**:
   Never conflate properties of the 728-periodic control $\Theta(\neg u_{\mathrm{per7}})$ (density $389/728$, period $728$) with the actual center column $c(t)$ (Problem 2 target density $1/2$) or the actual sideways row $\Psi(\mathrm{empty})$ beyond its certified agreement window $7 \le k \le 307$.

---

## 3. Master Directory of the Five Connected Scratch Workstreams & Their Distinct Roles

- **WS1 (`sideways_reset_words_20261104_v1`)**: *Mechanism discovery and generalization* (period-free local reset words, all-height $3h \to 4h$ alternating cascades, and the $0\,1^{3m+1}\,0$ family).
- **WS2 (`finite_band_trapezoid_sync_20261104_v1`)**: *Precise transfer guarantees* ($1 + 29 T_{\mathrm{lo}} \le k \le T_{\mathrm{hi}} + 1$ trapezoid synchronization and post-synchronization affine XOR pivot).
- **WS3 (`center_wire_and_gate_closure_20261104_v1`)**: *Closure and reusable interfaces* (zero-`sorry` `CenterWireScratch` triangle closure and Mathlib-free $2^w$ word-level gate fiber).
- **WS4 (`t2_survivor_diagnostics_20261104_v1`)**: *Counterexamples to proposed compression* ($D=23, w=12$ metadata-controlled antidiagonal suffix counterexample and $P=3..8$ survivor failure classification).
- **WS5 (`center_frequency_and_729_orbit_20261104_v1`)**: *Arithmetic/orbit interpretation and frequency diagnostics* (dyadic discrepancy/residual algebra, coprimality $\gcd(389, 728)=1$, and `729 = 1 + 728` orbit vs fixed-point structure).

| # | Scratch Directory | Core Mathematical Target | Starter Lean 4 Module (`0 sorryAx`) | Starter Python Probe & Output | Detailed Plan |
|---|---|---|---|---|---|
| **WS1** | [`scratch/sideways_reset_words_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1) | Universal sideways driver reset words (`010`, `0100`, `0101`), 4-step synchronization (`recon_sync4_of_010x`), **all-height $3h \to 4h$ alternating cascade induction** (`recon_force_black_of_hasAltZeroFirst`), and the **$0\,1^{3m+1}\,0$ infinite reset family** (`recon_force_black_of_0_ones3m1_0`). | [`SidewaysResetToRecon.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean) | [`probe_sideways_reset_cascades.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/probe_sideways_reset_cascades.py) $\to$ [`sideways_reset_cascade_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/sideways_reset_cascade_summary.json) | [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/PLAN.md) |
| **WS2** | [`scratch/finite_band_trapezoid_sync_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1) | Finite-Band Trapezoid Synchronization (`1 + 29*T_lo <= k <= T_hi + 1`, `recon_zero_eq_of_temporal_band`), finite-window pair propagation (`recon_agree_of_pair_agree_window`), and post-synchronization affine XOR pivot (`recon_aff_after_pair_agree`). | [`FiniteBandTrapezoidSync.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/FiniteBandTrapezoidSync.lean) | [`probe_trapezoid_sync_sharpness.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/probe_trapezoid_sync_sharpness.py) $\to$ [`trapezoid_sync_analysis_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/trapezoid_sync_analysis_summary.json) | [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/PLAN.md) |
| **WS3** | [`scratch/center_wire_and_gate_closure_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1) | Zero-`sorry` closure of `CenterWireScratch.lean` (`true_run_left_triangle`, `hcenter_forces_left_depth_periodic` via `TriangleProved`) + Mathlib-free word-level gate system & $2^w$ fiber count (`countWordSol_eq_two_pow_blackWeight`, Task `T4`). | [`CenterWireClosed.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/CenterWireClosed.lean), [`SingularGateWordLevel.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean) | Synced directly with [`CenterWireScratch.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/CenterWireScratch.lean) & [`SingularGateTransducers.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/SingularGateTransducers.lean) | [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/PLAN.md) |
| **WS4** | [`scratch/t2_survivor_diagnostics_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1) | Task `T2` constituent-failure diagnostics across all 66 surviving/skeleton-reduced primitive necklaces ($P \in \{3..8\}$), $\Delta = 5$ stage 9–13 continuation cross-checks, and Lean 4 certification of the $D = 23, w = 12$ metadata-controlled antidiagonal suffix counterexample. | [`T2AntidiagonalAndSurvivorCerts.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/T2AntidiagonalAndSurvivorCerts.lean) | [`probe_t2_survivor_weak_link.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/probe_t2_survivor_weak_link.py) $\to$ [`t2_survivor_failure_ledger.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/t2_survivor_failure_ledger.json) | [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/PLAN.md) |
| **WS5** | [`scratch/center_frequency_and_729_orbit_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1) | Problem 2 dyadic discrepancy & scale-to-scale residual identity ($2(A_{n+1} - 4A_n) = E_n$, $P_{n+1} - P_n = \frac{E_n}{8 T_n}$), coprimality period-minimality ($\gcd(389, 728) = 1$), and the `729 = 1 + 728` visited-orbit vs fixed-point dichotomy. | [`CenterFrequencyAnd729Ledger.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean) | [`probe_center_cancellation_and_729.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/probe_center_cancellation_and_729.py) $\to$ [`center_frequency_and_729_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/center_frequency_and_729_summary.json) | [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/PLAN.md) |

---

## 4. Detailed Breakdown of Each Workstream & How They Fit Together

### 4.1 Workstream 1 — [`scratch/sideways_reset_words_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1)
- **Ingested Physics Artifacts**:
  - [`SidewaysResetExperiment.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetExperiment.lean)
  - [`actual_sideways_reset_word_010_witnesses.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/actual_sideways_reset_word_010_witnesses.csv) (267 witnesses on $1 \le K \le 2035$, mean gap $7.635$, max gap $44$).
  - [`multirow_alternating_reset_cascade_tests.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/multirow_alternating_reset_cascade_tests.csv) ($h = 1 \dots 6$, $4^h$ initial state assignments checked, $0$ counterexamples).
- **What Is Already Certified in [`SidewaysResetToRecon.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean)**:
  - `recon_force_black_of_010`, `recon_reset_of_0100`, `recon_reset_of_0101`, `recon_sync4_of_010x`, and `not_finSupp_Psi_of_unbounded_row1_010`.
  - `recon_two_row_force_black_of_010101`: 2-row universal cascade (`010101` on row $t+2$ forces `010` on row $t+1$ and black on row $t$).
  - **All-Height Alternating Reset Cascade Induction ($3h \to 4h$)** (`recon_alt_pair_of_hasAltZeroFirst`, `hasAltZeroFirst_step`, `recon_force_black_of_hasAltZeroFirst`, `Theta_eq_true_of_hasAltZeroFirst`, `Psi_eq_true_of_hasAltZeroFirst`, `not_finSupp_Psi_of_unbounded_multirow_alt_cascade`): For all $h \ge 1$, an alternating zero-first word of length $3h$ on row $t + h$ at $K + 1 \dots K + 3h$ forces `recon a (K + 4 * h) t = true` regardless of the initial two-bit states of all $h$ lower rows!
  - **Second Infinite Reset Word Family ($0\,1^{3m+1}\,0$, $m \ge 0$)** (`recon_opp_after_01`, `recon_step_111_preserves_opp`, `recon_force_black_of_0_ones3m1_0`): Because `111` acts as the exact 3-cycle identity on opposite pairs, every word $0\,1^{3m+1}\,0$ on row $t + 1$ universally forces `recon a (K + 3 * m + 4) t = true`.
  - **Generic Full-State Reset Corollary ("Black Output Plus One Driver Bit")** (`recon_next_eq_not_driver_of_black`, `recon_reset_pair_of_0_ones3m1_0`, `recon_reset_pair_of_hasAltZeroFirst`): Once `recon a d t = true` is forced by any mechanism, the next sideways step satisfies `recon a (d + 1) t = !recon a d (t + 1)`, so appending `0` forces `(true, true)` and appending `1` forces `(true, false)`.
  - **Complete 12-State / 24-Edge Sideways Uncertainty Automaton Recognizer** (`stepMask`, `runMask`, `maskForcesBlack`, `maskIsFullReset`, `maskForcesPair`, `certified_uncertainty_automaton_12_states_24_edges`, `inMask_stepMask_of_inMask`, `inMask_runMask_of_inMask`, `run_forces_black_of_runMask`, `recon_force_black_of_runMask`, `reconPair_eq_of_runMask`): Certifies the exact subset-image transition graph from full uncertainty `mask = 15 = {00, 01, 10, 11}` across all 12 reachable states (`[15, 11, 7, 9, 6, 10, 5, 8, 4, 3, 2, 1]`) and 24 transitions (`sideways_driver_image_automaton_states.csv`, `sideways_driver_image_automaton_edges.csv`).
- **Actual-Table Scan & 12-State Automaton Classification ([`sideways_reset_cascade_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/sideways_reset_cascade_summary.json))**:
  - Across $k \le 2048$, the actual `u(empty)` table exhibits `267` alternating $3h$ witnesses at $h = 1$, `24` at $h = 2$, `1` at $h = 3$ ($K = 1504 \to 1516$), and `1` at $h = 4$ ($K = 1500 \to 1516$). Because every height-$h$ alternating cascade descends through a height-1 `010` witness at $K + 4(h - 1)$, its forced row-0 black cells are nested inside the `267` row-1 `010` forced depths.
  - Every suffix-minimal driver word reaching state `10 = {01, 11}` belongs to $0\,1^{3m+1}\,0$ ($m \ge 0$), because every `0` in `{15, 7, 11, 9, 5, 3}` followed by `1` merges into state `6 = {01, 10}`. For $m \ge 1$, $0\,1^{3m+1}\,0$ ends in `110`, so its forced black cells on row $t = 0$ are **100% disjoint** from `010`: on $k \le 2048$, `011110` ($m=1$) contributes `26` new forced black cells and `011111110` ($m=2$) contributes `4` new forced black cells (`297` combined).
  - Once any driver prefix enters state `10 = {01, 11}`, the next driver bit moves the automaton permanently into the closed full-reset sub-automaton `{8, 4, 2, 1}` (`8 = {11}`, `4 = {10}`, `2 = {01}`, `1 = {00}`). Allowing bounded-window continuations into masks `10`, `8`, and `2` on row $t = 1$ explains `416 / 1072` (`38.8%`) of all row-0 black cells on $7 \le k \le 2048$ at window length $L \le 4$, `578 / 1072` (`53.9%`) at $L \le 6$, `712 / 1072` (`66.4%`) at $L \le 8$, and `912 / 1072` (`85.1%`) at $L \le 12$.

### 4.2 Workstream 2 — [`scratch/finite_band_trapezoid_sync_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1)
- **Ingested Physics Artifacts**:
  - [`period7_reconstruction_cycle_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/period7_reconstruction_cycle_summary.json), [`period7_reconstruction_full_state_cycle.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/period7_reconstruction_full_state_cycle.csv), [`single_defect_reconstruction_cycle_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/single_defect_reconstruction_cycle_summary.json), [`sideways_period7_control_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/sideways_period7_control_summary.json), [`sideways_period7_control_comparison.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/sideways_period7_control_comparison.csv).
- **What Is Already Certified in [`FiniteBandTrapezoidSync.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/FiniteBandTrapezoidSync.lean)**:
  - `recon_agree_of_pair_agree_window`: Pair agreement at `(K, K+1)` + upper-row agreement on `[K+1, K+L]` propagates to `[K, K+L+1]`.
  - `recon_aff_after_pair_agree`: Post-synchronization generalization of `Rule30ZeroBoundary.recon_aff` along the causal diagonal `0 <= s < d`.
  - `recon_zero_eq_of_temporal_band`: Formalizes the Finite-Band Trapezoid Synchronization Theorem (`1 + 29 * T_lo <= k <= T_hi + 1`).
- **Assistant Next Steps (per [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/PLAN.md))**:
  - Instantiate `PairSync29 aPer7` directly with `EmptyRightPeriod7Sync29.recon_sync29_pair_of_upper_agree` and combine with Workstream 1's 4-step reset `recon_sync4_of_010x` to replace the worst-case $29 T_{\mathrm{lo}}$ slope with a local reset-word slope wherever `010x` occurs along the synchronization front.

### 4.3 Workstream 3 — [`scratch/center_wire_and_gate_closure_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1)
- **What Is Already Certified in [`CenterWireClosed.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/CenterWireClosed.lean) & [`SingularGateWordLevel.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean)**:
  - Both benchmark `sorry` declarations in [`CenterWireScratch.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/CenterWireScratch.lean) (`true_run_left_triangle`, `hcenter_forces_left_depth_periodic`) are now closed with **`0 sorryAx`** and **`0 Classical.choice`** by importing `TriangleProved`.
  - `wordGateSystem_iff_all_t`, `wordGateCompatible_iff_all_t`, and the Mathlib-free word-level $2^w$ fiber theorem `countWordSol_eq_two_pow_blackWeight` (Task `T4`) are proved with **`0 axioms`** in [`SingularGateWordLevel.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean) and synced to [`SingularGateTransducers.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/SingularGateTransducers.lean).
- **Assistant Next Steps (per [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/PLAN.md))**:
  - Add `countWordSol_eq_zero_of_incompat` and connect the word-level gate compatibility predicate `wordGateCompatible` to `Rule30DrivenLeft.L` for the $P = 5..8$ necklaces in Workstream 4.

### 4.4 Workstream 4 — [`scratch/t2_survivor_diagnostics_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1)
- **Ingested Physics Artifacts**:
  - [`antidiagonal_metadata_controlled_witness.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_metadata_controlled_witness.json), [`antidiagonal_suffix_counterexamples.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_counterexamples.json), [`antidiagonal_slice_census.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_slice_census.csv), [`antidiagonal_suffix_tests.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_tests.csv), [`antidiagonal_suffix_tests_with_metadata.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_tests_with_metadata.csv), [`delta5_continuation_crosscheck.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/delta5_continuation_crosscheck.csv), [`delta5_stage9_to13_families.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/delta5_stage9_to13_families.csv).
- **What Is Already Certified in [`T2AntidiagonalAndSurvivorCerts.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/T2AntidiagonalAndSurvivorCerts.lean)**:
  - `antidiag_metadata_controlled_suffix12_counterexample` & `no_suffix12_predictor_for_next_prevBit`: Certifies `REFUTED BY AN EXPLICIT WITNESS` for the hypothesis that `(prevBit, diagEven.length, diagOdd.length, suffix12(diagEven), suffix12(diagOdd))` determines the next forced bit `prevBit`.
- **Assistant Next Steps (per [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/PLAN.md))**:
  - Derive and certify the `col (-1)` skeleton equations for the 6 primitive $P = 5$ necklaces (`00001`, `00011`, `00101`, `00111`, `01011`, `01111`) and classify each survivor in `t2_survivor_failure_ledger.json` by whether its first constituent failure is Left-only, Right-only, or Joint Center-Gate.

### 4.5 Workstream 5 — [`scratch/center_frequency_and_729_orbit_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1)
- **Ingested Physics Artifacts**:
  - [`CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md), [`729_728_exploratory_research_note.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/729_728_exploratory_research_note.md), [`Rule_30_Cross_Framework_Research_Plan.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/Rule_30_Cross_Framework_Research_Plan.md), [`actual_rule30_center_first_65536.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_rule30_center_first_65536.csv), [`actual_rule30_center_frequency_check.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_rule30_center_frequency_check.csv), [`actual_center_728_step_blocks.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_center_728_step_blocks.csv), [`actual_center_nearby_lag_comparison.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_center_nearby_lag_comparison.csv).
- **What Is Already Certified in [`CenterFrequencyAnd729Ledger.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean)**:
  - `scaleResidual_eq_two_mul_ones_excess`, `dyadic_density_increment_identity`, and `certified_dyadic_checkpoint_ledger` ($N = 16 \dots 65536$, $D_n = [2, 6, 14, -44, -40, 170, 218]$, $E_n = [-2, -10, -100, 136, 330, -462]$; certifies the arithmetic consistency of the supplied checkpoint table, not an in-kernel evaluation of `Rule30.cell` up to $65536$).
  - `coprime_389_728` and `no_proper_divisor_of_728_divides_389`.
  - `stepDepthState14_zeroState14`, `iterDepthState14_add`, and `visited_729_orbit_and_zero_fixed_point_disjoint` (certifying return at step $729 = 1 + 728$ to step $1$, separation of all cycle states $k = 1 \dots 728$ from `initState14` and `zeroState14`, and no early return to `iterDepthState14 1` on $k = 2 \dots 728$).
- **Assistant Next Steps (per [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/PLAN.md))**:
  - Prove the general periodic block-sum divisibility lemma `minimal_period_of_coprime_block_sum` in `CenterFrequencyAnd729Ledger.lean`.

---

## 5. Single-Command Parallel Verification Across All 5 Workstreams on Modal (64 GB RAM / 16 vCPUs per Container)

To verify all 6 Lean 4 modules across all 5 new workstream folders in parallel on Modal:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"; $env:PYTHONUNBUFFERED="1"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --targets "../scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean,../scratch/finite_band_trapezoid_sync_20261104_v1/FiniteBandTrapezoidSync.lean,../scratch/center_wire_and_gate_closure_20261104_v1/CenterWireClosed.lean,../scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean,../scratch/t2_survivor_diagnostics_20261104_v1/T2AntidiagonalAndSurvivorCerts.lean,../scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean"
```

---

## 6. Isolated 64 GB Modal Laboratory for `AxiomMath/Stacks` (`leanprover/lean4:v4.34.0-rc2` + Mathlib)

To keep the core-only `Rule30PrizeKit-private` build (`leanprover/lean4:v4.29.0-rc8`, zero external dependencies) completely isolated from the `62,986`-file [`AxiomMath/Stacks`](file:///c:/Users/walla/source/repos/Stacks) repository (`leanprover/lean4:v4.34.0-rc2` + `mathlib`), we provide a separate cloud laboratory in [`scratch/stacks_modal_lab_20261104_v1/`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1):
- [`modal_stacks_runner.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/modal_stacks_runner.py): Clones `AxiomMath/Stacks` and runs `lake exe cache get` inside the Modal image layer (avoiding any `62,986`-file upload from Windows) with persistent volume `axiommath-stacks-build-vol`.
- [`Rule30StacksLabSmoke.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/Rule30StacksLabSmoke.lean): Mathlib-backed smoke module for linear algebra over `ZMod 2`, polynomial algebra, and number theory.
- [`PLAN.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/stacks_modal_lab_20261104_v1/PLAN.md): Architecture and usage guide.


