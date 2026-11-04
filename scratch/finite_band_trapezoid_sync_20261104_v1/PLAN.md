# Workstream 2 Execution Plan: Finite-Band Trapezoid Synchronization (`1 + 29 * T_lo <= k <= T_hi + 1`) & Post-Synchronization Affine Defect Pivot

## 1. Objective & Scope

This workstream formalizes the two theorems that bridge finite temporal agreement windows $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$ to row-$0$ spatial agreement and diagonal defect propagation:

1. **Finite-Band Trapezoid Synchronization Theorem (`recon_zero_eq_of_temporal_band`)**:
   If $a(t) = a_{\mathrm{per7}}(t)$ on a finite temporal band $T_{\mathrm{lo}} \le t \le T_{\mathrm{hi}}$, then combining `Rule30ZeroBoundary.recon_local` at row $T_{\mathrm{lo}}$ with $T_{\mathrm{lo}}$ downward applications of the 29-step window synchronization theorem guarantees:
   $$\forall k \in [1 + 29\,T_{\mathrm{lo}},\; T_{\mathrm{hi}} + 1],\qquad \operatorname{recon}(a, k, 0) = \operatorname{recon}(a_{\mathrm{per7}}, k, 0).$$
2. **Post-Synchronization Affine Defect Pivot (`recon_aff_after_pair_agree`)**:
   While [`Rule30ZeroBoundary.recon_aff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean#L593-L611) already proves diagonal XOR propagation of the first discrepancy after a prefix $[0, k)$, a **later temporal band** $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$ ($T_{\mathrm{lo}} > 0$) does not agree at $k = 0$ on $[0, T_{\mathrm{lo}})$. Instead, the two trajectories synchronize at depth $K_{\mathrm{sync}}(t) = 1 + 29(T_{\mathrm{lo}} - t)$. `recon_aff_after_pair_agree` proves that once two trajectories agree on the horizontal pairs `(K + (d - s), K + (d - s) + 1)` at row `t + s` along the diagonal `0 <= s < d`, a discrepancy at `(K + 1, t + d)` flips `(K + d + 1, t)` via XOR.

### Files in This Scratch Directory
- [`FiniteBandTrapezoidSync.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/FiniteBandTrapezoidSync.lean): Lean 4 formalization of `recon_pair_agree_step`, `recon_agree_of_pair_agree_window`, `recon_xor_step_of_pair_agree`, `recon_aff_after_pair_agree`, `recon_band_sync_downward`, and `recon_zero_eq_of_temporal_band`.
- [`probe_trapezoid_sync_sharpness.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/probe_trapezoid_sync_sharpness.py): Reproduces the trapezoid and control summaries from the ingested datasets.
- Ingested reference data:
  - [`period7_reconstruction_cycle_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/period7_reconstruction_cycle_summary.json)
  - [`period7_reconstruction_full_state_cycle.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/period7_reconstruction_full_state_cycle.csv)
  - [`single_defect_reconstruction_cycle_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/single_defect_reconstruction_cycle_summary.json)
  - [`sideways_period7_control_summary.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/sideways_period7_control_summary.json)
  - [`sideways_period7_control_comparison.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/finite_band_trapezoid_sync_20261104_v1/sideways_period7_control_comparison.csv)

---

## 2. Step-by-Step Assistant Tasks ("To the T")

### Task 2.1 — Verify `FiniteBandTrapezoidSync.lean` on the 64 GB Modal Container
Run from the repository root:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --target "../scratch/finite_band_trapezoid_sync_20261104_v1/FiniteBandTrapezoidSync.lean"
```
**Gate 2.1**: `EXIT: 0`, `0 sorryAx`, `0 Classical.choice`, all `#print axioms` depend at most on `[propext, Quot.sound]`.

### Task 2.2 — Connect `FiniteBandTrapezoidSync.lean` to `EmptyRightPeriod7Sync29.lean`
1. In [`EmptyRightPeriod7Sync29.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean), `recon_sync29_pair_of_upper_agree` already proves the exact 29-step pair-synchronization hypothesis `PairSync29 aPer7`.
2. Instantiate `recon_zero_eq_of_temporal_band` and `Theta_bnot_eq_of_sample_band` with `recon_sync29_pair_of_upper_agree` so that for any sample band $S_{\mathrm{lo}} \le s \le S_{\mathrm{hi}}$ where $u(s) = u_{\mathrm{per7}}(s)$, $\Theta(\neg u)(k) = \Theta(\neg u_{\mathrm{per7}})(k)$ for all $1 + 58 S_{\mathrm{lo}} \le k \le 2 S_{\mathrm{hi}} + 3$, and the first break at $s = S_{\mathrm{hi}} + 1$ flips $\Theta(\neg u)(2 S_{\mathrm{hi}} + 4) \neq \Theta(\neg u_{\mathrm{per7}})(2 S_{\mathrm{hi}} + 4)$ whenever $1 + 58 S_{\mathrm{lo}} \le 2 S_{\mathrm{hi}} + 2$.
3. Record all results in `WORKSTREAM_2_RESULTS.md`.

