# Workstream 3 Execution Plan: Zero-`sorry` Closure of `CenterWireScratch` & Word-Level Gate Fiber Count (`SingularGateWordLevel`)

## 1. Objective & Scope

This workstream closes the remaining benchmark items noted in `scratch/subdiag_inversion_20261103_v1/README.md`:

1. **Zero-`sorry` Closure of `CenterWireScratch.lean` ([`CenterWireClosed.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/CenterWireClosed.lean))**:
   - Imports `TriangleProved` (`Rule30Triangle.triangle_depth`, `neg`, `neg_add_two`).
   - Proves `true_run_left_triangle` and `hcenter_forces_left_depth_periodic` with **0 `sorryAx`** and **0 `Classical.choice`** (`[propext, Quot.sound]`).
   - Certifies `demand_exceeds_reach_of_le_rigidity` and `rigidity_shortfall_of_demand`.
2. **Word-Level Gate System & Mathlib-Free `2^w` Fiber Theorem ([`SingularGateWordLevel.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean))**:
   - Proves `wordGateSystem_iff_all_t` and `wordGateCompatible_iff_all_t`.
   - Proves Task `T4` (`countWordSol_eq_two_pow_blackWeight`): for any aligned boolean words `L, C, O : List Bool` satisfying `ListGateCompatible L C O`, `countWordSol L C O = 2 ^ (blackWeight C)`, without requiring Mathlib's `Finset.card_piFinset`.

---

## 2. Step-by-Step Assistant Tasks ("To the T")

### Task 3.1 — Verify `CenterWireClosed.lean` and `SingularGateWordLevel.lean` on the 64 GB Modal Container
Run from the repository root:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --targets "../scratch/center_wire_and_gate_closure_20261104_v1/CenterWireClosed.lean,../scratch/center_wire_and_gate_closure_20261104_v1/SingularGateWordLevel.lean"
```
**Gate 3.1**: Both targets finish with `EXIT: 0`, `0 sorryAx`, and `0 Classical.choice`.

### Task 3.2 — Sync Verified Closures Back Into `scratch/subdiag_inversion_20261103_v1/`
1. Copy `CenterWireClosed.lean` over `scratch/subdiag_inversion_20261103_v1/CenterWireScratch.lean` and `SingularGateWordLevel.lean` over `scratch/subdiag_inversion_20261103_v1/SingularGateTransducers.lean` (or import them), and update Section 0 of `scratch/subdiag_inversion_20261103_v1/README.md` so `CenterWireScratch.lean` shows `0 sorryAx` (`10` proved declarations) and `SingularGateTransducers.lean` shows `14` proved declarations.
2. Add the incompatible-word counterpart `countWordSol_eq_zero_of_incompat` to `SingularGateWordLevel.lean` (proving that if any coordinate `i` has `C_i = true` and `O_i = L_i`, then `countWordSol L C O = 0`).
3. Record all verification outputs in `WORKSTREAM_3_RESULTS.md`.

