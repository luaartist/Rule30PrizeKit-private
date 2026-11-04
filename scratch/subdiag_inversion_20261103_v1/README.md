# subdiag_inversion_20261103_v1 — progress, state, and TODO

Date: 2026-11-03. Branch `seam-exploration`. **Nothing committed. Module untouched. Nothing deleted.**
Read this first; every other file is referenced below with its verified status.

## 1. Build state (measured, not asserted)

| file | 0-axiom decls | sorryAx decls | errors |
|---|---|---|---|
| `Rule30DiagonalInversion.lean` | 7 | 0 | 0 |
| `CenterWireScratch.lean` | 4 | 2 (named) | 0 |
| `RightwardJacobi.lean` | 4 | 0 | 0 |
| `SingularGateTransducers.lean` | 11 | 0 | 0 |
| `RedundancyCheck.lean` | #check only — both instances proved | 0 | 0 |
| `TransducerRedundancy.lean` | #check only | 0 | 0 |
| `InductionAttempt.lean` | 0 | 1 | **2 — red by design** |

Verify from `scratch/placeholder_theoretical_branches_20261101_v1`:
`lake env lean ..\subdiag_inversion_20261103_v1\<file>.lean`

## 2. What is genuinely established

**Gated inversions (5), `0 axioms`** — `Rule30DiagonalInversion.lean`: `diag_invert_lower`,
`diag_invert_mid_of_false`, `diag_clamp_lower_of_true`, `diag_reset_of_mid_true`,
`diag_toggle_of_mid_false`; plus `colPeriodic_iff_defect_zero` (Phase 2a) and
`center_period_iff_cross_diag_eq_fixed_diag` / `cross_diag_locking_of_diagPeriodic` (Phase 4).

**Centre wires, depths 1–5, `0 axioms`** — `CenterWireScratch.lean`:
`center_true_forces_left_two` … `_five`, each `(!)^d(cell (s+d) 0)` given a run of `d` trues; plus
`reach_demand_gap` and two named `sorry`s (`true_run_left_triangle`,
`hcenter_forces_left_depth_periodic`).

**Centre recurrence and gate algebra, `0 axioms`** — `SingularGateTransducers.lean`: 11 decls
including `gate_eq`, `true_center_gate_law`, `countSol_{false,true_compat,true_incompat}` (1/2/0),
`centre_recurrence_{via_neighbours,black,white}`, and `gate_law_as_seam_A`.

**Parametric solvency, `[propext, Quot.sound]`** — `demand_exceeds_reach_of_le_rigidity`,
`rigidity_shortfall_of_demand`: shortfall `≥ t0 − c + 1` with **`P` and `K` provably neutral**.
Solvency needs `c ≥ t0 + 1 ≥ 55` against a current `c = 25`.

**Five measured negatives** — all in `../slack_horizon_sharpness_20261103_v1/`: pool sharpness
(324 configs), uniform baseline, `orCol` density/gaps (density ½, gaps `log₂N`), §1v decimation prefix
(≤ 6 terms vs 15–49 needed), compensation lifetime (persists 0/14).

## 3. Retracted — do not re-propose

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

## 4. Archive verdict on `triangle_aux` — SUPERSEDED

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

## 5. TODO — in the order the evidence supports

**T1 (highest value, cheapest).** Enumerate all `2^P` words for `P = 3…8` (510 words); classify each
against the package's exclusions — unconditional (`not_eventuallyPeriodic_of_long_one_runs`,
`not_eventually_zero_ones`), conditional (`no_long_black_run`, `no_black_white_run`,
`no_white_run_11`), or **surviving**. Output: the exact finite remainder. Converts "the remainder is
balanced blocks" into a named list, and decides whether to continue or stop.

**T2.** For each survivor, measure which constituent fails first — left evolution, right evolution,
or the centre equation — using `periodic_window` / `masked_jen` as the diverging witness. Directs the
next proof at the actual weak link.

**T3.** Decide whether the **corrected** triangle is worth proving *after* T1. If survivors have
short runs, the triangle is irrelevant to them. Candidate shape:

```lean
theorem left_triangle_permutive (d s : Nat) (hrun : ∀ i ≤ d, cell (s + i) 0 = true) :
    (∀ j ≤ d, ∀ p, -((d - j) : Int) ≤ p → p < 0 → cell (s + j) p = cell s p)
  ∧ (∀ j ≤ d, cell (s + j) (-((d + 1 - j) : Int)) = neg j (…))
```

Status: **shape only, not verified, not attempted.** It may be an instance of `permutive_aux` with the
seed pair `(s, s-with-edge-flipped)` — in which case T3 reduces to Q2 and should be archived too.

**T4 (infrastructure).** Port the gate algebra to word level over `Fin P → Bool` without Mathlib, to
carry the `2^w` fiber count. Obligation from `ROUND2_CORRECTIONS.md` §B.

## 6. The one sentence to carry forward

A hypothetical periodic centre cannot satisfy **all** of the left evolution, the right evolution, and
the centre equation — but a contradiction may come from the **left alone**, the **right alone**, or
the two **combined**. No assumption that all three are needed, and no assumption about which side is
the weak one. T1 and T2 are how that gets decided rather than guessed.


## 7. Certified Empty-Right Clock Window (`B = 274`), Two-Convention Identity, and `AntidiagState` Probe (2026-11-03)

| Artifact | Status | Summary |
|---|---|---|
| `PeriodicWordClassifierP3to8.lean` & `T1_PERIODIC_WORDS_P3_TO_8_LEDGER.md` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` | Complete `T1` 504-word classifier (`P ∈ {3..8}`), importing `TriangleProved`, separating the 12 unconditional `p_min = 1` constant words from the 6 `p_min = 2` alternating words conditional on `Rule30PeriodTwo.Q01`. |
| `EmptyRightClockWindow274.lean` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` | Certifies the 1-step vacuum shift identity `drv_bnot_altCol_empty_succ`, the full-time period-14 crystal `drv_altCol_empty_period14_window_2_291`, the sampled period-7 windows `u_empty_period7_window_1_145` (Convention A: `altCol(2s) = true`) and `u_bnot_altCol_empty_period7_window_1_145` (Convention B: `!altCol(2s) = false`), endpoint sharpness (`s = 0` and `s = 146`), and the clock margin bound `Psi_empty_last_black_ge_274` / `not_Psi_empty_supported_below_274` (`W ≥ 274`). |
| `EmptyRightDefectControl599.lean` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` (Modal 64 GB RAM, `112.19s`) | Certifies all 10 Milestone 5 (Candidate 5B) declarations: unconditional sideways coalescence `Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven` ($\forall k \ge 7$), free-bit agreement `u_empty_eq_uHat_upto_152` and first break `u_empty_153_ne_uHat_153`, row agreement `Psi_empty_eq_Theta_bnot_uHat_upto_307` and `Psi_empty_eq_Theta_bnot_uPer7_window_7_307`, first row break `Psi_empty_308_ne_Theta_bnot_uHat_308`, `Psi_empty_599_eq_true`, `Psi_empty_black_count_599` ($326$ black cells), `Psi_empty_last_black_ge_599`, and `not_Psi_empty_supported_below_599`. |
| `EmptyRightPeriod7ControlCycle728.lean` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` (Modal 64 GB RAM, `1.27s`) | Certifies the exact $14 \times 728$ spatio-temporal torus of the pure period-7 control `aPer7`, proving `Theta_bnot_uPer7_periodic_728`, `Theta_bnot_uPer7_pos_728_eq_true` ($\Theta(\neg u_{\mathrm{per7}})(728(q+1)) = \mathrm{true}$), `exists_gt_Theta_bnot_uPer7_eq_true`, and `Theta_bnot_uHat_periodic_728_of_ge_seven`. |
| `EmptyRightPeriod7Sync29.lean` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` (Modal 64 GB RAM, `133.00s`) | Certifies the universal 29-step sideways synchronization theorem across all $4 \times 14 \times 728 = 40,768$ state/phase/column triples (`recon_sync29_pair_of_upper_agree`, `recon_row_sync29_of_upper_agree`), and propagates arbitrary temporal cutoffs $T$ (`recon_eq_aPer7_of_temporal_cutoff`, `recon_sync_downward_of_temporal_cutoff`, `recon_zero_eq_aPer7_of_temporal_cutoff`, threshold $29T + 1$) and sample cutoffs $S$ (`Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff`, `Theta_bnot_periodic_728_of_sample_cutoff`, `exists_gt_Theta_bnot_eq_true_of_sample_cutoff`, threshold $58S + 1$). |
| `../slack_horizon_sharpness_20261103_v1/SlackHorizonSharpness.lean` | `EXIT: 0`, `0 sorryAx`, `0 Classical.choice` (Modal 64 GB RAM, `5.01s`) | Certifies both `slack_horizon_at_k_eq_P_forces_u_eq_U` and `early_collapse_witness_54_3_4` via row-buffered dynamic programming (`buildInitRow`, `stepCellRow`, `iterStepCellRow`, `fastPoolBit`) and term-mode `.trans`/`congrArg` pool-refinement chains. |
| `modal_lean_runner.py` | Active (Modal 64 GB RAM / 16 vCPU, pre-baked images `im-Vfy7zyiKSYc7xupr93GlRa` & `im-TMQiqyrcyfMG9JpXCYRXsN`) | Remote 64 GB RAM / 16 vCPU Lean 4 runner on Modal with pre-baked `Rule30PeriodTwoSideways` and `ErrorConnector_Section3_GeneralPeriodAndBlockTree` dependencies, live `[STDOUT]`/`[STDERR]` + 5-second `[Modal Heartbeat]` streaming, single-file `--target` and parallel `--targets` execution, and hard 240s/300s timeout guards. |
| `EMPTY_RIGHT_CLOCK_WINDOW_274_REPORT.md`, `probe_empty_right_clock.py`, `probe_empty_right_clock.wls` | Verified in Python & Wolfram | Documents why the one-line phase flip between `altCol(2s) = false` (`Rule30PeriodTwo.lean`) and `altCol(2s) = true` (`Rule30PeriodTwoCoupled.lean` / `Rule30PeriodTwoSideways.lean`) shifts `drv` on `empty` by 1 step while preserving the exact window `1 ≤ s ≤ 145` and margin `B = 274`, and confirms the finite plateau at `B = 274` up to `s = 2500`. |
| `probe_antidiag_pure_step.py` & `antidiag_pure_step_experiment.json` | Verified in Python | Reproduces `delta12InitStates` (5/5 seeds) and `delta12RankingCert` (9 reachable states) bit-for-bit from `BranchA_TailDescent.lean`, and exports full trajectories and failure reasons (`GM_only`, `probe_only`, `both`) for `Delta ∈ {12..24}`. |