# Workstream 5 Execution Plan: Center Frequency Discrepancy Ledger ($D_N, E_n$), Coprimality Period-Minimality ($\gcd(389, 728) = 1$), and the `729 = 1 + 728` Orbit vs Fixed-Point Dichotomy

## 1. Objective & Scope

This workstream formalizes the rigorous algebraic, number-theoretic, and finite-orbit results from [`CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md) and [`729_728_exploratory_research_note.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/729_728_exploratory_research_note.md):

1. **Dyadic Discrepancy & Scale-to-Scale Residual Algebra ([`CenterFrequencyAnd729Ledger.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean))**:
   - Proves `scaleResidual_eq_two_mul_ones_excess` and `dyadic_density_increment_identity`: for $T_{n+1} = 4 T_n$, $D_n = 2 A_n - T_n$, and $E_n = D_{n+1} - 4 D_n$, $2(A_{n+1} - 4 A_n) = E_n$ (so $P_{n+1} - P_n = \frac{E_n}{8 T_n}$).
   - Certifies `certified_dyadic_checkpoint_ledger` for $N \in \{16, 64, 256, 1024, 4096, 16384, 65536\}$ with $D_n = [2, 6, 14, -44, -40, 170, 218]$ and $E_n = [-2, -10, -100, 136, 330, -462]$.
   - *Explicit Scope Distinction*: `certified_dyadic_checkpoint_ledger` certifies the **arithmetic consistency** of the supplied checkpoint table `dyadicCheckpoints` (whose counts were obtained and cross-checked in the computational center-column run); it does not evaluate `Rule30.cell` up to $t = 65536$ inside the Lean kernel.
2. **Coprimality Period-Minimality (`coprime_389_728`, `no_proper_divisor_of_728_divides_389`)**:
   - Certifies $\gcd(389, 728) = 1$ and proves that no proper divisor $p \mid 728$ ($1 \le p < 728$) satisfies $(728 / p) \mid 389$.
3. **The Two Distinct `729 = 1 + 728` Structures (`stepDepthState14_zeroState14`, `iterDepthState14_add`, `visited_729_orbit_and_zero_fixed_point_disjoint`)**:
   - Certifies that `zeroState14 = (0^14, 0^14)` is an exact fixed point of `stepDepthState14`, while from `initState14 = (0^14, aPer7Vec14)`:
     1. `iterDepthState14 729 = iterDepthState14 1` (return at step $729 = 1 + 728$ to step $1$),
     2. `initState14 ≠ zeroState14`,
     3. Every cycle state on $k = 1 \dots 728$ is distinct from `initState14` and `zeroState14`, and for $k = 2 \dots 728$ never returns early to `iterDepthState14 1` (certifying minimal period $728$ from $k = 1$).

### Files in This Scratch Directory
- [`CenterFrequencyAnd729Ledger.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean)
- [`probe_center_cancellation_and_729.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/probe_center_cancellation_and_729.py)
- [`CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/CENTER_CANCELLATION_AND_SIDEWAYS_SYNTHESIS_NOTE.md)
- [`729_728_exploratory_research_note.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/729_728_exploratory_research_note.md)
- [`Rule_30_Cross_Framework_Research_Plan.md`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/Rule_30_Cross_Framework_Research_Plan.md)
- [`actual_rule30_center_first_65536.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_rule30_center_first_65536.csv)
- [`actual_rule30_center_frequency_check.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_rule30_center_frequency_check.csv)
- [`actual_center_728_step_blocks.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_center_728_step_blocks.csv)
- [`actual_center_nearby_lag_comparison.csv`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/center_frequency_and_729_orbit_20261104_v1/actual_center_nearby_lag_comparison.csv)

---

## 2. Step-by-Step Assistant Tasks ("To the T")

### Task 5.1 — Verify `CenterFrequencyAnd729Ledger.lean` on the 64 GB Modal Container
Run from the repository root:
```powershell
$env:PYTHONUTF8="1"; $env:PYTHONIOENCODING="utf-8"
& "C:\Users\walla\AppData\Local\Programs\Python\Python312\Scripts\modal.exe" run `
  scratch/subdiag_inversion_20261103_v1/modal_lean_runner.py `
  --target "../scratch/center_frequency_and_729_orbit_20261104_v1/CenterFrequencyAnd729Ledger.lean"
```
**Gate 5.1**: `EXIT: 0`, `0 sorryAx`, `0 Classical.choice`.

### Task 5.2 — Formalize the General Coprimality Period-Minimality Theorem (`minimal_period_of_coprime_block_sum`)
1. Prove in `CenterFrequencyAnd729Ledger.lean` the general theorem: for any boolean sequence `f : Nat → Bool` that is `P`-periodic from `k0` (`∀ k ≥ k0, f (k + P) = f k`), if `1 ≤ p < P`, `P % p = 0`, and `f` were also `p`-periodic from `k0`, then the sum of `(if f (k0 + i) then 1 else 0)` over `0 ≤ i < P` equals `(P / p) * sum_p`, so `(P / p)` divides the `P`-block ones count `W`.
2. Combine this with `no_proper_divisor_of_728_divides_389` to give a second, purely number-theoretic proof of `Theta_bnot_uPer7_no_smaller_period_ge_one` for divisors `p | 728`.
3. Record all findings in `WORKSTREAM_5_RESULTS.md`.
