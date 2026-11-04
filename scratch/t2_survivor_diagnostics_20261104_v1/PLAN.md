# Workstream 4 Execution Plan: `T2` Survivor Constituent-Failure Diagnostics (`P = 3..8`), Antidiagonal Suffix Counterexamples, and $\Delta = 5$ Continuation Cross-Checks

## 1. Objective & Scope

This workstream executes Task `T2` from `scratch/subdiag_inversion_20261103_v1/README.md` on the 66 surviving/skeleton-reduced primitive necklaces from [`T1_PERIODIC_WORDS_P3_TO_8_LEDGER.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/T1_PERIODIC_WORDS_P3_TO_8_LEDGER.md), and certifies the antidiagonal suffix counterexamples in Lean 4:

1. **Certified Antidiagonal Metadata-Controlled Suffix Counterexample ([`T2AntidiagonalAndSurvivorCerts.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/T2AntidiagonalAndSurvivorCerts.lean))**:
   - Certifies `antidiag_metadata_controlled_suffix12_counterexample` and `no_suffix12_predictor_for_next_prevBit` (`0 sorryAx`, `0 Classical.choice`): even when controlling for `(D = 23, stage = 1, prevBit = false)` and matching the last `12` bits of both `diagEven` and `diagOdd`, two reachable `AntidiagState` instances produce opposite next forced bits (`true` vs `false`).
2. **`T2` Survivor Weak-Link Diagnostics ([`probe_t2_survivor_weak_link.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/probe_t2_survivor_weak_link.py))**:
   - Evaluates all 66 primitive necklaces across $P \in \{3..8\}$ ($2$ at $P=3$, $3$ at $P=4$, $6$ at $P=5$, $9$ at $P=6$, $18$ at $P=7$, $28$ at $P=8$), recording `black_weight`, `gate_fiber_2_pow_w`, `max_cyclic_true_run`, `even_triangle_onset_bound_T_lt`, and actual-orbit departure times, and outputs `t2_survivor_failure_ledger.json`.
3. **Ingested Reference Datasets**:
   - [`antidiagonal_metadata_controlled_witness.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_metadata_controlled_witness.json)
   - [`antidiagonal_suffix_counterexamples.json`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_counterexamples.json)
   - [`antidiagonal_slice_census.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_slice_census.csv)
   - [`antidiagonal_suffix_tests.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_tests.csv)
   - [`antidiagonal_suffix_tests_with_metadata.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/antidiagonal_suffix_tests_with_metadata.csv)
   - [`delta5_continuation_crosscheck.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/delta5_continuation_crosscheck.csv)
   - [`delta5_stage9_to13_families.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/t2_survivor_diagnostics_20261104_v1/delta5_stage9_to13_families.csv)

---

## 2. Step-by-Step Assistant Tasks ("To the T")

### Task 4.1 — Verify `T2AntidiagonalAndSurvivorCerts.lean` on the 64 GB Modal Container
Run from the repository root:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --target "../scratch/t2_survivor_diagnostics_20261104_v1/T2AntidiagonalAndSurvivorCerts.lean"
```
**Gate 4.1**: `EXIT: 0`, `0 sorryAx`, `0 Classical.choice`.

### Task 4.2 — Extend `probe_t2_survivor_weak_link.py` to Measure Left (`Rule30DrivenLeft.L` / `masked_jen`) vs Right (`drv`) vs Center-Gate First-Failure Horizon
1. For each of the 6 primitive necklaces at $P = 5$ (`00001`, `00011`, `00101`, `00111`, `01011`, `01111`), compute the forced column-`-1` and column-`1` skeleton constraints analogously to `Rule30PeriodFourSkeleton.lean` (`skeleton_0001`, `skeleton_0011`, `column_m1_0111`).
2. Identify which $P = 5$ necklaces admit a local `col (-1)` skeleton reduction (`Rule30MaskedJen.left_of_black` + `left_of_white`) and certify those skeleton lemmas in `T2AntidiagonalAndSurvivorCerts.lean`.
3. Document the complete constituent-failure table in `WORKSTREAM_4_RESULTS.md`.

