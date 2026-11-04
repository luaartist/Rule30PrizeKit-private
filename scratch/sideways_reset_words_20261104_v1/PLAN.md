# Workstream 1 Execution Plan: Universal Sideways Driver Reset Words (`010`, `0100`, `0101`) & Multi-Row Reset Cascades

## 1. Objective & Scope

This workstream develops and certifies the **Period-Free Sideways Reset-Word Route** toward `CQ01Empty` ($\neg\operatorname{FinSupp}(\Psi(\mathrm{empty}))$) without assuming that $u(\mathrm{empty})$ stays close to the 728-periodic control $u_{\mathrm{per7}}$.

### Files in This Scratch Directory
- [`SidewaysResetExperiment.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetExperiment.lean): Ingested finite-state sideways transducer (`force_black_010`, `reset_0100`, `reset_0101`).
- [`actual_sideways_reset_word_010_witnesses.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/actual_sideways_reset_word_010_witnesses.csv): Ingested ledger of 267 occurrences of the reset word `010` in row $t = 1$ of the actual `u(empty)` reconstruction up to depth $2048$.
- [`SidewaysResetToRecon.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/SidewaysResetToRecon.lean): Lean 4 bridge connecting `force_black_010`, `reset_0100`, and `reset_0101` directly to `Rule30ZeroBoundary.recon`, `Theta`, and `Rule30PeriodTwoSideways.Psi`.
- [`probe_sideways_reset_cascades.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/sideways_reset_words_20261104_v1/probe_sideways_reset_cascades.py): Python verification of the 267 witnesses and exhaustive search for 2-row universal cascade words in row $t = 2$ that force `010`, `0100`, or `0101` in row $t = 1$.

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

### Task 1.2 — Multi-Row Reset Cascade Theorem (`recon_row2_forces_row1_010`)
1. Run `python scratch/sideways_reset_words_20261104_v1/probe_sideways_reset_cascades.py` and inspect `sideways_reset_cascade_summary.json`.
2. Notice that the 6-bit word `010011` (or `010101`) on row $t + 2$ at depths `K + 1 .. K + 6` first resets row $t + 1$ at `(K + 4, K + 5)` via `0100` / `0101` and then steps deterministically to produce `0, 1, 0` in row $t + 1$, which in turn forces a black cell in row $t$ at depth `K + 8`!
3. Formalize in `SidewaysResetToRecon.lean`:
   - `recon_two_row_force_black`: Explicit 2-row universal reset word on row $t + 2$ that forces `recon a (K + 7) t = true` (or `K + 8`) independently of **both** the initial pair at row $t + 1$ and the initial pair at row $t$.
   - `not_finSupp_Psi_of_unbounded_row_m_cascade`: Generalize `not_finSupp_Psi_of_unbounded_row1_010` to an arbitrary fixed row $t = m$ via a universal $m$-row cascade word.

### Task 1.3 — Certified Finite Witness Ledger for Actual `Psi empty` via Row-1 `010` Words
1. Using the last witness $K = 2042$ in `actual_sideways_reset_word_010_witnesses.csv` (which forces $\Psi(\mathrm{empty})(2045) = \mathrm{true}$ in Lean's 1-based depth indexing where $K_{\mathrm{CSV}} = K + 1$), test how far row-buffered dynamic programming on `recon (alt (fun s => !u empty s))` can certify `HasRow1Reset010` beyond $K = 599$ within the 240s Modal timeout.
2. Record every outcome in `WORKSTREAM_1_RESULTS.md` using the mandatory 4-status classification (`PROVED`, `REFUTED BY AN EXPLICIT WITNESS`, `OPEN AFTER THIS ATTEMPT`, `BROKEN FORMALIZATION`).

