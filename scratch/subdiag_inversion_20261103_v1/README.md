# subdiag_inversion_20261103_v1 — Current Verified Status & Historical Ledger

Date: 2026-11-03. Branch: `seam-exploration`.

---

## 0. Current Verified Status (Read First)

Every Lean 4 file below has been verified from `scratch/placeholder_theoretical_branches_20261101_v1` via:
`lake env lean ..\subdiag_inversion_20261103_v1\<file>.lean`

| File | Build Status | `sorryAx` | `Classical.choice` | Summary of Current Verified Content |
|---|---|---|---|---|
| `EmptyRightPeriod7Sync29.lean` | `EXIT: 0` (Modal 64 GB RAM, `150.03s`) | `0` | `0` | Certifies the universal 29-step sideways synchronization theorem across all $4 \times 14 \times 728 = 40,768$ state/phase/column triples (`runPairFrom_sync29`, `recon_sync29_pair_of_upper_agree`, `recon_row_sync29_of_upper_agree`), and propagates co-finite temporal cutoffs $T$ (`recon_eq_aPer7_of_temporal_cutoff`, `recon_sync_downward_of_temporal_cutoff`, `recon_zero_eq_aPer7_of_temporal_cutoff`, threshold $1 + 29T$) and sample cutoffs $S$ (`Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff`, `Theta_bnot_periodic_728_of_sample_cutoff`, `exists_gt_Theta_bnot_eq_true_of_sample_cutoff`, threshold $1 + 58S$). |
| `EmptyRightPeriod7ControlCycle728.lean` | `EXIT: 0` (Modal 64 GB RAM, `15.02s`) | `0` | `0` | Certifies the $O(14)$-width depth-state vector representation `DepthState14` (`stepDepthState14_reconState14`, `iterDepthState14_init`), the exact full-state return `reconState14_729_eq_1` ($k = 729$ equals $k = 1$), all-depth periodicity `reconState14_periodic_728` and `recon_aPer7_periodic_728` ($\forall k \ge 1, t \ge 0$), scalar periodicity `Theta_bnot_uPer7_periodic_728` ($k \ge 1$) and `Theta_bnot_uHat_periodic_728` ($k \ge 7$), infinitely many black cells (`exists_gt_Theta_bnot_uPer7_eq_true`, `exists_gt_Theta_bnot_uHat_eq_true`), and minimal positive period $728$ (`Theta_bnot_uPer7_no_smaller_period_ge_one`, `Theta_bnot_uPer7_no_smaller_period_ge_seven`, `Theta_bnot_uHat_no_smaller_period_ge_seven`). Restored from `1de69e0` (530 lines) after being zeroed in `649e3b6` and reverified on the 64 GB Modal container. |
| `EmptyRightDefectControl599.lean` | `EXIT: 0` (Modal 64 GB RAM, `115.02s`) | `0` | `0` | Certifies `Psi_empty_599_eq_true` ($\Psi(\mathrm{empty})(599) = \mathrm{true}$), `Psi_empty_black_count_599` ($326$ black cells in $1\dots 599$), `not_Psi_empty_supported_below_599` ($W \ge 599$), single-defect period-7 control comparison (`u_empty_eq_uHat_upto_152`, `u_empty_153_ne_uHat_153`, `Psi_empty_eq_Theta_bnot_uHat_upto_307`, `Psi_empty_eq_Theta_bnot_uPer7_window_7_307`, `Psi_empty_308_ne_Theta_bnot_uHat_308`), and unconditional $s = 0$ sideways defect coalescence `Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven` ($\forall k \ge 7$). |
| `EmptyRightClockWindow274.lean` | `EXIT: 0` (Modal 64 GB RAM, `15.01s`) | `0` | `0` | Certifies the 1-step vacuum shift identity `drv_bnot_altCol_empty_succ` across both `altCol` phase conventions, the full-time period-14 crystal `drv_altCol_empty_period14_window_2_291`, the sampled period-7 windows `u_empty_period7_window_1_145` and `u_bnot_altCol_empty_period7_window_1_145`, endpoint sharpness (`s = 0` and `s = 146`), and the clock margin bound `Psi_empty_last_black_ge_274` / `not_Psi_empty_supported_below_274` ($W \ge 274$). |
| `../slack_horizon_sharpness_20261103_v1/SlackHorizonSharpness.lean` | `EXIT: 0` (Modal 64 GB RAM, `5.00s`) | `0` | `0` | Certifies both `slack_horizon_at_k_eq_P_forces_u_eq_U` and `early_collapse_witness_54_3_4` via row-buffered dynamic programming (`buildInitRow`, `stepCellRow`, `iterStepCellRow`, `fastPoolBit`) and term-mode `.trans`/`congrArg` pool-refinement chains. |
| `PeriodicWordClassifierP3to8.lean` | `EXIT: 0` | `0` | `0` | Complete `T1` 504-word classifier ($P \in \{3..8\}$), importing `TriangleProved`, separating the 12 unconditional $p_{\min} = 1$ constant words from the 6 $p_{\min} = 2$ alternating words conditional on `Rule30PeriodTwo.Q01` (`T1_PERIODIC_WORDS_P3_TO_8_LEDGER.md`). |
| `TriangleProved.lean` | `EXIT: 0` (Modal 64 GB RAM, `2.28s`) | `0` | `0` | Proves `tri_pair`, `triangle_depth`, and `triangle_aux_recovered` for arbitrary depth $d$ (`CORRECTION_TRIANGLE_PROVED.md`). |
| `CenterWireScratch.lean` | `EXIT: 0` (Modal 64 GB RAM) | `0` | `0` | All 10 declarations (`center_true_forces_left_{two..five}`, `true_run_left_triangle`, `hcenter_forces_left_depth_periodic`, `reach_demand_gap`, `demand_exceeds_reach_of_le_rigidity`, `rigidity_shortfall_of_demand`, `hcenter_left_two_periodic`) proved with `0 sorryAx` and `0 Classical.choice` via `TriangleProved.lean`. |
| `SingularGateTransducers.lean` | `EXIT: 0` (Modal 64 GB RAM) | `0` | `0` | All 14 declarations (`gate_eq`, `true_center_gate_law`, `countSol_{false,true_compat,true_incompat}`, `centre_recurrence_{via_neighbours,black,white}`, `gate_law_as_seam_A`, `wordGateSystem_iff_all_t`, `wordGateCompatible_iff_all_t`, `countWordSol_eq_two_pow_blackWeight`) proved with `0 sorryAx` and `0 Classical.choice`. |
| `Rule30DiagonalInversion.lean` | `EXIT: 0` | `0` | `0` | 7 declarations (`0 axioms`): 5 gated diagonal inversions, `colPeriodic_iff_defect_zero`, and `center_period_iff_cross_diag_eq_fixed_diag` / `cross_diag_locking_of_diagPeriodic`. |
| `RightwardJacobi.lean` | `EXIT: 0` | `0` | `0` | 4 declarations (`0 axioms`), documented in `RETRACTION_RIGHTWARD_MAP.md`. |
| `RedundancyCheck.lean` & `TransducerRedundancy.lean` | `EXIT: 0` (Modal 64 GB RAM, `1.52s`) | `0` | `0` | `#check`-only redundancy verifications (`ROUND2_CORRECTIONS.md`). |
| `InductionAttempt.lean` | **2 errors (red by design)** | `1` | — | Preserved as the historical failed induction shape before `TriangleProved.lean` (`CORRECTION_TRIANGLE_PROVED.md`). |

### Companion Reports & Reproducible Scripts in This Directory
- `EMPTY_RIGHT_CLOCK_WINDOW_274_REPORT.md`, `probe_empty_right_clock.py`, `probe_empty_right_clock.wls`, `empty_right_clock_probe_results.json`: Two-convention vacuum shift identity, period-7 clock window ($B = 274$), Candidate 5B controlled defect-propagation study, certified 728-cycle analysis, certified 40,768-case 29-step synchronization (`EmptyRightPeriod7Sync29.lean`), and analysis of the transfer gap between actual-prefix agreement and reference synchronization.
- `modal_lean_runner.py`: Pre-baked 64 GB RAM / 16 vCPU Modal runner with live `[STDOUT]`/`[STDERR]` and 5-second `[Modal Heartbeat]` streaming plus 240s/300s hard timeouts.
- `T1_PERIODIC_WORDS_P3_TO_8_LEDGER.md`, `generate_t1_ledger.py`: Complete classification of all 504 periodic words for $P \in \{3..8\}$.
- `probe_antidiag_pure_step.py`, `antidiag_pure_step_experiment.json`: Exact reproduction of `delta12InitStates` and `delta12RankingCert` from `BranchA_TailDescent.lean` and trajectory scan for $\Delta \in \{12..24\}$ (restored from `1de69e0` after being zeroed in `649e3b6`).

---

## Historical Snapshot (Initial Session State — Preserved for Provenance)

> **Note:** Sections 1–6 below record the initial session snapshot prior to proving `TriangleProved.lean`, repairing `CenterWireScratch.lean` and `SingularGateTransducers.lean`, completing `T1` (`PeriodicWordClassifierP3to8.lean`), and certifying Milestones 4–6 (`EmptyRightClockWindow274.lean`, `EmptyRightDefectControl599.lean`, `EmptyRightPeriod7ControlCycle728.lean`). It is preserved without deletion for audit provenance; see **Section 0 above** for the current verified status.

### 1. [Historical] Build state (initial snapshot)

| file | 0-axiom decls | sorryAx decls | errors |
|---|---|---|---|
| `Rule30DiagonalInversion.lean` | 7 | 0 | 0 |
| `CenterWireScratch.lean` | 4 | 2 (named, since closed in `CenterWireScratch.lean`) | 0 |
| `RightwardJacobi.lean` | 4 | 0 | 0 |
| `SingularGateTransducers.lean` | 11 (since expanded to 13) | 0 | 0 |
| `RedundancyCheck.lean` | #check only — both instances proved | 0 | 0 |
| `TransducerRedundancy.lean` | #check only | 0 | 0 |
| `InductionAttempt.lean` | 0 | 1 | **2 — red by design** |

Verify from `scratch/placeholder_theoretical_branches_20261101_v1`:
`lake env lean ..\subdiag_inversion_20261103_v1\<file>.lean`

### 2. [Historical] What is genuinely established (initial snapshot)

**Gated inversions (5), `0 axioms`** — `Rule30DiagonalInversion.lean`: `diag_invert_lower`,
`diag_invert_mid_of_false`, `diag_clamp_lower_of_true`, `diag_reset_of_mid_true`,
`diag_toggle_of_mid_false`; plus `colPeriodic_iff_defect_zero` (Phase 2a) and
`center_period_iff_cross_diag_eq_fixed_diag` / `cross_diag_locking_of_diagPeriodic` (Phase 4).

**Centre wires, depths 1–5, `0 axioms`** — `CenterWireScratch.lean`:
`center_true_forces_left_two` … `_five`, each `(!)^d(cell (s+d) 0)` given a run of `d` trues; plus
`reach_demand_gap` and two named `sorry`s (`true_run_left_triangle`,
`hcenter_forces_left_depth_periodic` — both now proved with `0 sorryAx` via `TriangleProved.lean`).

**Centre recurrence and gate algebra, `0 axioms`** — `SingularGateTransducers.lean`: 11 decls
including `gate_eq`, `true_center_gate_law`, `countSol_{false,true_compat,true_incompat}` (1/2/0),
`centre_recurrence_{via_neighbours,black,white}`, and `gate_law_as_seam_A`.

**Parametric solvency, `[propext, Quot.sound]`** — `demand_exceeds_reach_of_le_rigidity`,
`rigidity_shortfall_of_demand`: shortfall `≥ t0 − c + 1` with **`P` and `K` provably neutral**.
Solvency needs `c ≥ t0 + 1 ≥ 55` against a current `c = 25`.

**Five measured negatives** — all in `../slack_horizon_sharpness_20261103_v1/`: pool sharpness
(324 configs), uniform baseline, `orCol` density/gaps (density ½, gaps `log₂N`), §1v decimation prefix
(≤ 6 terms vs 15–49 needed), compensation lifetime (persists 0/14).

### 3. Retracted — do not re-propose

| retraction | recorded in |
|---|---|
| `or_not_not` — false when both operands true | `CENTER_WIRE_RESULTS.md` §7 |
| Rule 30 is "bi-permutive" — it is left-permutive **only** | `THREE_CORRECTIONS_AND_THE_RIGHTWARD_MAP.md` |
| "nonlinearity is `F ⊙ F`" — it is `F ⊙ (Y⁻¹F)` | same |
| "`ker₂` unbounded closes D4" — inverted; `(1110000)^∞` has `|ker₂| = 21` | same; `ROUND2_CORRECTIONS.md` |
| F3 "deficit grows like 2.5K" — it is the uniform baseline | `CORRELATION_SCAN.md` |
| "anti-recency" — 10/14 was small-sample; n=324 shows none | `AUDIT.md` §A8 |
| the four "rightward" lemmas are new — instances of `left_of_black`/`left_of_white` | `RETRACTION_RIGHTWARD_MAP.md` |
| "first unsaturated arithmetic" — it *is* the saturation identity | same |
| "leftward ⟹ always exactly one" — per equation yes, per **system** no | `ROUND2_CORRECTIONS.md` |
| transducers `Φ^L`/`Φ^R` are new — they are `Rule30DrivenLeft.L` + `cell_eq_L` | same |

**Standing process rule:** before claiming anything new, `#check` the **index-general and
package-general** form. Three redundancies in a row came from skipping this.

### 4. Archive verdict on `triangle_aux` — SUPERSEDED

> **CORRECTION 2026-11-03.** This section's Q3 answer was **wrong**. The triangle **is proved** —
> see `CORRECTION_TRIANGLE_PROVED.md` and `TriangleProved.lean` (`tri_pair`, `triangle_depth`,
> `triangle_aux_recovered`, all `0 sorryAx`, `[propext, Quot.sound]`). `L_step` must be solved for its
> *deeper* input, which makes depth a valid induction parameter. The "not well-founded" diagnosis, the
> "distance to the boundary is the measure" claim, and the "no new content beyond the five instances"
> claim are all struck. What survives from this section: the theorem needs a long true run, and
> `reach_demand_gap` blocks its Sub-25 consumer. Read §4 through the correction file.

**Statement as written** (`InductionAttempt.lean`):
```lean
theorem triangle_aux : ∀ n : Nat, ∀ d : Nat, d ≤ n → ∀ s : Nat,
    (∀ i : Nat, i ≤ d → cell (s + i) 0 = true) → L d s = neg d (cell (s + d) 0)
```

**Q1 — Does it impose a new relation on a reachable seed-derived state?**
*Partly, and already banked.* Given a true-run, yes: depth `d` is `±` the centre at `s+d`. But that
content **is** the five proved depths `d = 1…5`. The general form adds no relation beyond its own
instances, and its hypothesis (`d + 1` consecutive trues) is capped at `P − 1` by
`run_length_le_period_sub_one` (35cy).

**Q2 — Is it a specialization of `light_cone`, `permutive_aux`, `cell_eq_L`, or another theorem?**
**Not literally.** `light_cone` / `permutive_aux` compare two *seeds* `s, s'`; `triangle_aux` is about
one orbit. **But its mechanism is `permutive_aux`'s**, and `permutive_aux` is the *seed-sensitive*
form — strictly the more useful object. See Q3.

**Q3 — Does its induction preserve every needed boundary condition?**
**No, and this is the real finding.** `permutive_aux` (`Rule30DrivenLeft.lean:308`) carries the
boundary as an explicit **second conjunct**:

```lean
permutive_aux (hag) (hd) : ∀ j ≤ k,
    (∀ p, -((k - j) : Int) ≤ p → p < 0 → L c s j p = L c s' j p)       -- shrinking window
  ∧ L c s j (-((k + 1 - j) : Int)) = !L c s' j (-((k + 1 - j) : Int))   -- FLIP at the window edge
```

`light_cone` (line 287) similarly tracks `-((k + 1 - j) : Int)`. **My `triangle_aux` carries no window
index at all** — it states agreement at a single depth and drops the edge term. That is why the
induction did not go through: not merely `neg`-transparency, but **an amputated induction
hypothesis**. The correct statement must be `permutive_aux`-shaped: invariant *plus* flipped edge,
indexed by the shrinking window `-(k+1-j)`.

**Q4 — If proved, which explicit compatibility equation would it force to fail?**
**None.** The hypothesis needs `d + 1` consecutive trues; `reach_demand_gap` shows the reach `P − 1`
never meets the demand `u − 25` with `u ≥ 54` once `T ≥ 54`. A proved `triangle_aux` would force
nothing to fail.

**Q5 — Arbitrary periodic driver, or restricted word class?**
**Restricted.** It needs a true run of length `d + 1`.
`periodic_center_cannot_be_all_true_on_period` denies runs of a full period; 35cy caps the rest at
`P − 1`.

**Verdict: archive as an attempt.** The five answers identify no new mathematical content. Recorded
so it is not re-attempted in this form.

### 5. [Historical] TODO — in the order the evidence supports (initial snapshot)

**T1 (completed in `PeriodicWordClassifierP3to8.lean`).** Enumerate all `2^P` words for `P = 3…8` (510 words); classify each
against the package's exclusions — unconditional (`not_eventuallyPeriodic_of_long_one_runs`,
`not_eventually_zero_ones`), conditional (`no_long_black_run`, `no_black_white_run`,
`no_white_run_11`), or **surviving**. Output: the exact finite remainder. Converts "the remainder is
balanced blocks" into a named list, and decides whether to continue or stop.

**T2.** For each survivor, measure which constituent fails first — left evolution, right evolution,
or the centre equation — using `periodic_window` / `masked_jen` as the diverging witness. Directs the
next proof at the actual weak link.

**T3 (completed in `TriangleProved.lean`).** Decide whether the **corrected** triangle is worth proving *after* T1. If survivors have
short runs, the triangle is irrelevant to them. Candidate shape:

```lean
theorem left_triangle_permutive (d s : Nat) (hrun : ∀ i ≤ d, cell (s + i) 0 = true) :
    (∀ j ≤ d, ∀ p, -((d - j) : Int) ≤ p → p < 0 → cell (s + j) p = cell s p)
  ∧ (∀ j ≤ d, cell (s + j) (-((d + 1 - j) : Int)) = neg j (…))
```

Status: **proved in `TriangleProved.lean` (`tri_pair`, `triangle_depth`, `triangle_aux_recovered`).**

**T4 (completed in `SingularGateTransducers.lean`).** Port the gate algebra to word level over `Fin P → Bool` without Mathlib, to
carry the `2^w` fiber count. Obligation from `ROUND2_CORRECTIONS.md` §B.

### 6. The one sentence to carry forward

A hypothetical periodic centre cannot satisfy **all** of the left evolution, the right evolution, and
the centre equation — but a contradiction may come from the **left alone**, the **right alone**, or
the two **combined**. No assumption that all three are needed, and no assumption about which side is
the weak one. T1 and T2 are how that gets decided rather than guessed.
