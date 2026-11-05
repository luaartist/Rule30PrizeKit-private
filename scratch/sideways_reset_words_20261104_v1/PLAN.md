# Workstream 1 Execution Plan: Universal Sideways Driver Reset Words (`010`, `0100`, `0101`) & Multi-Row Reset Cascades

## 1. Objective & Scope

This workstream develops and certifies the **Period-Free Sideways Reset-Word Route** toward `CQ01Empty` ($\neg\operatorname{FinSupp}(\Psi(\mathrm{empty}))$) without assuming that $u(\mathrm{empty})$ stays close to the 728-periodic control $u_{\mathrm{per7}}$.

### Files in This Scratch Directory
- [`SidewaysResetExperiment.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetExperiment.lean): Ingested finite-state sideways transducer (`force_black_010`, `reset_0100`, `reset_0101`).
- [`actual_sideways_reset_word_010_witnesses.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/actual_sideways_reset_word_010_witnesses.csv): Ingested ledger of 267 occurrences of the reset word `010` in row $t = 1$ of the actual `u(empty)` reconstruction up to depth $2048$.
- [`multirow_alternating_reset_cascade_tests.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/multirow_alternating_reset_cascade_tests.csv): Ingested exhaustive verification table for heights $h = 1 \dots 6$ ($4^h$ initial two-bit state assignments across the $h$ lower rows, $0$ counterexamples).
- [`sideways_driver_image_automaton_states.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/sideways_driver_image_automaton_states.csv) & [`sideways_driver_image_automaton_edges.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/sideways_driver_image_automaton_edges.csv): Ingested 12-state / 24-edge transition tables for the exact subset-image automaton of $(x, y) \mapsto (y, u \oplus (x \lor y))$ starting from full uncertainty $S = \{00, 01, 10, 11\}$ (`mask = 15`).
- [`SidewaysResetToRecon.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean): Lean 4 module (`EXIT: 0`, `5.01s`, `0 sorryAx`, `0 Classical.choice`) proving:
  1. The 1-row reset theorems (`recon_force_black_of_010`, `recon_reset_of_0100`, `recon_reset_of_0101`, `recon_sync4_of_010x`, `not_finSupp_Psi_of_unbounded_row1_010`),
  2. The 2-row cascade theorem (`recon_two_row_force_black_of_010101`),
  3. **The All-Height Alternating Reset Cascade Induction ($3h \to 4h$)** (`recon_alt_pair_of_hasAltZeroFirst`, `hasAltZeroFirst_step`, `recon_force_black_of_hasAltZeroFirst`, `Theta_eq_true_of_hasAltZeroFirst`, `Psi_eq_true_of_hasAltZeroFirst`, `not_finSupp_Psi_of_unbounded_multirow_alt_cascade`),
  4. **The Second Infinite Reset Family ($0\,1^{3m+1}\,0$, $m \ge 0$)** (`recon_opp_after_01`, `recon_step_111_preserves_opp`, `recon_force_black_of_0_ones3m1_0`),
  5. **Generic Full-State Reset Corollary ("Black Output Plus One Driver Bit")** (`recon_next_eq_not_driver_of_black`, `recon_reset_pair_of_0_ones3m1_0`, `recon_reset_pair_of_hasAltZeroFirst`),
  6. **Complete 12-State Sideways Uncertainty Automaton Recognizer & WS1-to-WS2 Interface** (`stepMask`, `runMask`, `maskForcesBlack`, `maskIsFullReset`, `maskForcesPair`, `certified_uncertainty_automaton_12_states_24_edges`, `inMask_stepMask_of_inMask`, `inMask_runMask_of_inMask`, `run_forces_black_of_runMask`, `recon_force_black_of_runMask`, `reconPair_eq_of_runMask`, `recon_sync_of_runMask_fullReset`), and
  7. **Zero-Output Rigidity & Window Black-Forcing Hierarchy** (`recon_upper_false_of_three_false`, `recon_three_window_black_of_upper_true`, `not_finSupp_lower_of_not_finSupp_upper`, `recon_pair_nonzero_of_runMask`, `recon_zero_output_three_iff`, `recon_three_output_black_of_five_words`).
- [`probe_sideways_reset_cascades.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/probe_sideways_reset_cascades.py) & [`sideways_reset_cascade_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/sideways_reset_cascade_summary.json): Python verification of `actual_sideways_reset_word_010_witnesses.csv`, `multirow_alternating_reset_cascade_tests.csv`, `sideways_driver_image_automaton_states.csv`, `sideways_driver_image_automaton_edges.csv`, and actual-table multi-row, multi-family, and 12-state automaton witness classification up to depth $2048$.

---

## 2. Comparison Against Existing Package Theorems (Anti-Redundancy Check)

Before adding any declaration, note the exact division between existing modules and this workstream:
- [`Rule30ZeroBoundaryStripe.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryStripe.lean) proves `stripe_absorb` in the **forward time evolution** `zrow L t k` from the odd-depth stripe `…10101`.
- [`SidewaysResetToRecon.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean) operates in the **sideways depth evolution** `recon a k t` (`recon_two`), where row $t + 1$ acts as the upper driver for row $t$:
  - `recon_force_black_of_010`: `010` at $(K+1, K+2, K+3)$ on row $t + 1$ forces `recon a (K + 4) t = true` for all 4 state pairs `(recon a K t, recon a (K + 1) t)`.
  - `recon_reset_of_0100` & `recon_reset_of_0101`: `0100` and `0101` reset the full 2-bit depth state `(recon a (K + 4) t, recon a (K + 5) t)` to `(true, true)` and `(true, false)` respectively.
  - `recon_sync4_of_010x`: Any shared `010x` word on row $t + 1$ synchronizes two trajectories in **4 depth steps** (vs. 29 steps in the worst case over `aPer7`).
  - `not_finSupp_Psi_of_unbounded_row1_010`: Reduces `¬ FinSupp (Psi R)` to infinitely many `010` occurrences on row $t = 1$.

---

## 3. Step-by-Step Assistant Tasks ("To the T")

### Task 1.1 — Verify `SidewaysResetToRecon.lean` on the 64 GB Modal Container
Run from the repository root:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --target "../scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean"
```
**Gate 1.1**: `EXIT: 0`, `0 sorryAx`, `0 Classical.choice`, all `#print axioms` depend at most on `[propext, Quot.sound]`.

### Task 1.2 — Multi-Row, Multi-Family & Complete 12-State Automaton Recognizer
1. **Completed in `SidewaysResetToRecon.lean`**:
   - Proved the all-height alternating reset cascade induction (`hasAltZeroFirst_step` + `recon_force_black_of_hasAltZeroFirst` + `not_finSupp_Psi_of_unbounded_multirow_alt_cascade`): for every $h \ge 1$, an alternating zero-first word of length $3h$ on row $t + h$ at $K + 1 \dots K + 3h$ forces `recon a (K + 4 * h) t = true`.
   - Proved the second infinite 1-row reset family (`recon_force_black_of_0_ones3m1_0`): for every $m \ge 0$, the word $0\,1^{3m+1}\,0$ on row $t + 1$ at $K + 1 \dots K + 3m + 3$ forces `recon a (K + 3 * m + 4) t = true` (yielding `26` new forced black cells from `011110` and `4` from `011111110` on $k \le 2048$ that are 100% disjoint from the `267` `010`-forced black cells, for `297` combined forced black depths).
   - Proved the generic full-state reset corollary (`recon_next_eq_not_driver_of_black`, `recon_reset_pair_of_0_ones3m1_0`, `recon_reset_pair_of_hasAltZeroFirst`): any black-forcing pattern at depth $d$ plus one additional driver bit $u(d)$ pins the full 2-bit state `(recon a d t, recon a (d + 1) t)` to `(true, !u(d))`.
   - Proved the complete 12-state / 24-edge sideways uncertainty automaton (`certified_uncertainty_automaton_12_states_24_edges`, `inMask_stepMask_of_inMask`, `inMask_runMask_of_inMask`, `run_forces_black_of_runMask`, `recon_force_black_of_runMask`, `reconPair_eq_of_runMask`).
2. **Structural Classification on Actual Row $t = 1$ ($k \le 2048$, $1,072$ black cells on $7 \le k \le 2048$)**:
   - Every suffix-minimal driver word reaching state `10 = {01, 11}` belongs to $0\,1^{3m+1}\,0$ (`297` forced black depths), because every `0` in `{15, 7, 11, 9, 5, 3}` followed by `1` merges into state `6 = {01, 10}`.
   - Continuing from state `10` into the absorbing full-reset sub-automaton `{8, 4, 2, 1}` explains `416 / 1072` (`38.8%`) of row-0 black cells at window length $L \le 4$, `578 / 1072` (`53.9%`) at $L \le 6$, `712 / 1072` (`66.4%`) at $L \le 8$, and `912 / 1072` (`85.1%`) at $L \le 12$.

### Task 1.3 — Certified Finite Witness Ledger for Actual `Psi empty` via Row-1 `010` Words
1. Using the last witness $K = 2042$ in `actual_sideways_reset_word_010_witnesses.csv` (which forces $\Psi(\mathrm{empty})(2045) = \mathrm{true}$ in Lean's 1-based depth indexing where $K_{\mathrm{CSV}} = K + 1$), test how far row-buffered dynamic programming on `recon (alt (fun s => !u empty s))` can certify `HasRow1Reset010` beyond $K = 599$ within the 240s Modal timeout.
2. Record every outcome in `WORKSTREAM_1_RESULTS.md` using the mandatory 4-status classification (`PROVED`, `REFUTED BY AN EXPLICIT WITNESS`, `OPEN AFTER THIS ATTEMPT`, `BROKEN FORMALIZATION`).

