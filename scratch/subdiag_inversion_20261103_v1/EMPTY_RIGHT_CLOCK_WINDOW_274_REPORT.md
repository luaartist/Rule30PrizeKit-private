# Empty-Right Period-7 Clock Window (`B = 274`), Two-Convention Vacuum Shift Identity, and Candidate 5B Controlled Defect-Propagation Study

## 1. Executive Summary

We independently reproduced, analyzed in Python ([`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py)) and Wolfram Language ([`probe_empty_right_clock.wls`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.wls)), and certified in Lean 4 ([`EmptyRightClockWindow274.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean) and [`EmptyRightDefectControl599.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean)) both the Milestone 4 period-7 clock window (`B = 274`) and the Milestone 5 (Candidate 5B) controlled defect-propagation results for the empty-right boundary trace

$$u(\mathrm{empty})(s) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(2s + 1, 1).$$

1. **Two-Convention Vacuum Shift Identity**: During the initial reproduction in [`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py), a one-line flip of the alternating center phase between the repository's two conventions—`altCol(2s) = false` ([`Rule30PeriodTwo.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean#L219-L220)) vs `altCol(2s) = true` ([`Rule30PeriodTwoCoupled.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean#L34) and [`Rule30PeriodTwoSideways.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L63-L67))—revealed that **both phase conventions produce the exact same maximal period-7 window $1 \le s \le 145$ ($s_0 = 1, \ell = 151, p = 7$) and the exact same clock margin $B = 274$**, governed by the 1-step vacuum shift identity $\operatorname{drv}(\neg\mathrm{altCol}, \mathrm{empty})(t + 1, p) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t, p)$.
2. **Certified Support Exclusion Below `599`** ([`EmptyRightDefectControl599.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean)):
   - Certifies $\Psi(\mathrm{empty})(599) = \mathrm{true}$ (`Psi_empty_599_eq_true`), $326$ black cells in $1\dots 599$ (`Psi_empty_black_count_599`), and $W < 599 \Longrightarrow \neg(\forall k > W,\ \Psi(\mathrm{empty})(k) = \mathrm{false})$ (`not_Psi_empty_supported_below_599`).
3. **Controlled Defect-Propagation & Coalescence**:
   - The single-defect period-7 control $\widehat u(0) = 1,\ \widehat u(s) = u(1 + ((s - 1)\bmod 7))$ ($s \ge 1$) agrees with $u(\mathrm{empty})$ on $0 \le s \le 152$ and first departs at $s = 153$ ($u(\mathrm{empty})(153) = 0 \neq 1 = \widehat u(153)$).
   - Their reconstructed rows agree on $0 \le k \le 307$ (`Psi_empty_eq_Theta_bnot_uHat_upto_307`, by `Theta_dep`) and first depart at depth $k = 308$ ($\Psi(\mathrm{empty})(308) = 1 \neq 0 = \Theta(\neg\widehat u)(308)$).
   - **Unconditional Sideways Coalescence of the $s = 0$ Defect** (`Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven`): The initial defect at $s = 0$ between $\widehat u$ and the pure period-7 control $u_{\mathrm{per7}}$ only flips depths $k \in \{2, 3, 5, 6\}$ and is **completely absorbed for all $k \ge 7$**:
     $$\forall k \ge 7,\qquad \Theta(\neg\widehat u)(k) = \Theta(\neg u_{\mathrm{per7}})(k).$$
     Consequently, on the entire window $7 \le k \le 307$, $\Psi(\mathrm{empty})(k)$ is identical to the pure period-7 reconstruction $\Theta(\neg u_{\mathrm{per7}})(k)$ (`Psi_empty_eq_Theta_bnot_uPer7_window_7_307`), which has exact spatial period $K = 728 = 2^3 \cdot 7 \cdot 13$ ($389$ black cells per $728$ depths, maximum white-cell run $7$).

---

## 2. The Two-Convention Discovery and the 1-Step Vacuum Shift Identity

### 2.1 Why the Two Repository Conventions Differ by a 1-Step Shift on `empty`

The repository uses two opposite phase conventions for an alternating center column:
- **Convention A (`1010...`, [`Rule30PeriodTwoCoupled.altCol`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean#L34) / [`Rule30PeriodTwoSideways`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L63-L67))**:
  $$\mathrm{altCol}(2s) = \mathrm{true}, \qquad \mathrm{altCol}(2s + 1) = \mathrm{false}.$$
- **Convention B (`0101...`, [`Rule30PeriodTwo.Q01`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean#L219-L220))**:
  $$\neg\mathrm{altCol}(2s) = \mathrm{false}, \qquad \neg\mathrm{altCol}(2s + 1) = \mathrm{true}.$$

When the initial right half is `empty` ($\mathrm{empty}(p) = \mathrm{false}$ for all $p \ge 1$), starting with a white center cell $\neg\mathrm{altCol}(0) = \mathrm{false}$ at $t = 0$ means the entire half-line $p \ge 0$ is white at $t = 0$. Consequently, at $t = 1$, every cell $p \ge 1$ remains white ($\mathrm{false}$) while column $0$ becomes $\neg\mathrm{altCol}(1) = \mathrm{true} = \mathrm{altCol}(0)$.

By induction on $t$, this yields the **1-Step Vacuum Shift Identity** (certified in [`drv_bnot_altCol_empty_succ`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean#L51-L65)):

$$\forall t, p \ge 0,\qquad \operatorname{drv}(\neg\mathrm{altCol}, \mathrm{empty})(t + 1, p) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t, p).$$

### 2.2 Side-by-Side Comparison of the Two Conventions

| Observable | Convention A (`altCol(2s) = true`, `1010...`) | Convention B (`!altCol(2s) = false`, `0101...`) |
|---|---|---|
| **Sampled time in `drv altCol empty`** | Odd steps $t = 2s + 1$ | Even steps $t = 2s$ |
| **First 20 samples ($s = 0\dots 19$)** | `1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0` | `0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1` |
| **Repeating 7-bit word ($s \in [1, 145]$)** | `0, 0, 0, 1, 0, 1, 0` (weight $2$) | `1, 0, 1, 0, 1, 0, 1` (weight $4$) |
| **Left endpoint mismatch ($s = 0$ vs $s = 7$)** | $u(0) = 1 \neq 0 = u(7)$ | $u_{\mathrm{odd}}(0) = 0 \neq 1 = u_{\mathrm{odd}}(7)$ |
| **Maximal period-7 window ($u(s+7) = u(s)$)** | **$1 \le s \le 145$** ($0$ mismatches) | **$1 \le s \le 145$** ($0$ mismatches) |
| **Right endpoint break ($s = 146$ vs $s = 153$)** | $u(146) = 1 \neq 0 = u(153)$ (at $t = 307$) | $u_{\mathrm{odd}}(146) = 0 \neq 1 = u_{\mathrm{odd}}(153)$ (at $t = 306$) |
| **Clock window parameters $(s_0, \ell, p)$** | $(1, 151, 7)$ | $(1, 151, 7)$ |
| **Clock margin $B = 2\ell + 2 - 2s_0 - 4p$** | **$274$** | **$274$** |
| **Reconstructed `Theta(!u)` at depth $274$** | **`Psi(empty)[274] = 1`** (sharp at $m = 274$) | `Theta(!u_odd)[274] = 0`, `Theta(!u_odd)[275] = 1` |

---

## 3. Spacetime Mechanism of the Period-14 Crystal and Observed Margin Scan (`s <= 2500, p <= 250`)

Both $u_{\mathrm{even}}(s)$ and $u_{\mathrm{odd}}(s)$ inherit their period-7 window from the **full-time period-14 crystal window** at column $p = 1$ of $\operatorname{drv}(\mathrm{altCol}, \mathrm{empty})$ (certified in [`drv_altCol_empty_period14_window_2_291`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean#L204-L212)):

$$\forall t \in [2, 291],\qquad \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t + 14, 1) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t, 1).$$

Scanning all $0 \le s \le 2500$ ($t \le 5001$) and all shifts $1 \le p \le 250$ in [`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py) finds **10 windows** with positive clock margin $B = 2\ell + 2 - 2s_0 - 4p > 0$ (all multiples $p = 7k$, $1 \le k \le 10$, of the initial crystal $[1, 152]$), with a **maximum observed margin of $274$ within the tested scan**.

---

## 4. Candidate 5B: Controlled Defect-Propagation Study and Invariant Audit

### 4.1 Actual vs. Single-Defect Period-7 Control ($\widehat u$) vs. Pure Period-7 Control ($u_{\mathrm{per7}}$)

Define the two periodic controls:
- **Single-defect period-7 control**: $\widehat u(0) = u(\mathrm{empty})(0) = 1$, and $\widehat u(s) = u(\mathrm{empty})(1 + ((s - 1)\bmod 7))$ for $s \ge 1$.
- **Pure period-7 control**: $u_{\mathrm{per7}}(s) = u(\mathrm{empty})(1 + ((s - 1)\bmod 7))$ for all $s \ge 0$ (so $u_{\mathrm{per7}}(0) = 0$).

| Quantity | Actual $\Psi(\mathrm{empty})$ | Single-Defect Control $\Theta(\neg\widehat u)$ | Pure Period-7 Control $\Theta(\neg u_{\mathrm{per7}})$ | Lean 4 Certification |
|---|---|---|---|---|
| **Free-bit agreement with $u(\mathrm{empty})$** | All $s \ge 0$ | $0 \le s \le 152$ (first mismatch at $s = 153$: $0$ vs $1$) | $1 \le s \le 152$ (mismatches at $s = 0$ and $s = 153$) | [`u_empty_eq_uHat_upto_152`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L349-L359), [`u_empty_153_ne_uHat_153`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L373-L375) |
| **Row agreement with $\Psi(\mathrm{empty})$** | All $k \ge 0$ | $0 \le k \le 307$ (first mismatch at $k = 308$: $1$ vs $0$) | $7 \le k \le 307$ (differs at $k \in \{2, 3, 5, 6\}$ and $k = 308$) | [`Psi_empty_eq_Theta_bnot_uHat_upto_307`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L379-L383), [`Psi_empty_308_ne_Theta_bnot_uHat_308`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L422-L425) |
| **Value at depth $k = 599$** | **`1`** | `1` | `1` | [`Psi_empty_599_eq_true`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L428-L435) |
| **Black cells in $1 \le k \le 599$** | **`326`** | `328` | `328` | [`Psi_empty_black_count_599`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L438-L444) |
| **Largest white-cell run in $1 \dots 599$** | **$8$ white cells** ($k \in [559, 566]$, black-to-black spacing $9$: $558 \to 567$) | **$7$ white cells** ($k \in [366, 372]$, black-to-black spacing $8$: $365 \to 373$) | **$7$ white cells** ($k \in [366, 372]$, black-to-black spacing $8$: $365 \to 373$) | Computed in Python & Wolfram |
| **Exact spatial period in $k$** | Non-periodic on tested range | **$K = 728$ for all $k \ge 7$** | **$K = 728$ for all $k \ge 1$** ($389$ blacks / $728$) | [`Theta_bnot_uPer7_periodic_728`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7ControlCycle728.lean#L369-L372), [`Theta_bnot_uHat_periodic_728_of_ge_seven`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7ControlCycle728.lean#L387-L393) |

### 4.2 Sideways Defect Coalescence (Why $\Theta(\neg\widehat u)(k) = \Theta(\neg u_{\mathrm{per7}})(k)$ for All $k \ge 7$) and Universal 29-Step Synchronization

In the sideways reconstruction recurrence

$$M(t, k + 2) = M(t + 1, k + 1) \oplus \big(M(t, k + 1) \vee M(t, k)\big),$$

whenever two trajectories share the same upper row $M(t + 1, \cdot)$ and both hit $M(t, k + 1) = 1$, the OR gate $M(t, k + 1) \vee M(t, k) = 1$ absorbs any discrepancy in $M(t, k)$, causing row $t$ to **coalesce permanently** for all depths $\ge k + 1$.

- For the $s = 0$ ($t = 1$) defect between $\widehat u$ and $u_{\mathrm{per7}}$:
  1. For all $t \ge 2$ and all $k \ge 0$, $\widehat M(t, k) = M_{\mathrm{per7}}(t, k)$ (`recon_uHat_eq_uPer7_of_ge_two`).
  2. At $t = 1$, $\widehat M(1, k)$ and $M_{\mathrm{per7}}(1, k)$ differ only at $k \in \{1, 2\}$ and coalesce for **all $k \ge 3$** (`recon_uHat_eq_uPer7_t1_of_ge_three`).
  3. At $t = 0$, $\Theta(\neg\widehat u)(k)$ and $\Theta(\neg u_{\mathrm{per7}})(k)$ differ only at $k \in \{2, 3, 5, 6\}$ and coalesce for **all $k \ge 7$** ([`Theta_bnot_uHat_eq_Theta_bnot_uPer7_of_ge_seven`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightDefectControl599.lean#L265-L269)).
- **Certified Universal 29-Step Synchronization ([`EmptyRightPeriod7Sync29.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean))**:
  - Across all $4 \times 14 \times 728 = 40,768$ state/phase/column triples $(a, b) \in \{0, 1\}^2$, $t \bmod 14$, and $(k - 1) \bmod 728$ of the $14 \times 728$-periodic table $M_{\mathrm{per7}}(t, k)$ driven by $M_{\mathrm{per7}}(t + 1, \cdot)$, **every trajectory synchronizes by depth $k + 29$** ([`recon_sync29_pair_of_upper_agree`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L430-L443) and [`recon_row_sync29_of_upper_agree`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L469-L476)).
  - **Temporal Cutoff $T$ vs. Sample Cutoff $S$**:
    - If a column-1 sequence $a : \mathbb{N} \to \mathrm{Bool}$ agrees with $a_{\mathrm{per7}} = \mathrm{alt}(\neg u_{\mathrm{per7}})$ for all $t \ge T$, downward induction on $r = T - t$ proves $\operatorname{recon}(a, 0, k) = \operatorname{recon}(a_{\mathrm{per7}}, 0, k)$ for all $k \ge 29T + 1$ ([`recon_zero_eq_aPer7_of_temporal_cutoff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L510-L514)).
    - If a sampled sequence $u : \mathbb{N} \to \mathrm{Bool}$ agrees with $u_{\mathrm{per7}}$ for all $s \ge S$, then $\mathrm{alt}(\neg u)$ agrees with $a_{\mathrm{per7}}$ for all $t \ge 2S$ ([`alt_bnot_eq_aPer7_of_sample_cutoff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L521-L535)), so $\Theta(\neg u)(k) = \Theta(\neg u_{\mathrm{per7}})(k)$ for all $k \ge 58S + 1$ ([`Theta_bnot_eq_Theta_bnot_uPer7_of_sample_cutoff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L539-L545)), forcing eventual spatial period $728$ ([`Theta_bnot_periodic_728_of_sample_cutoff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L549-L556)) and infinitely many black cells ([`exists_gt_Theta_bnot_eq_true_of_sample_cutoff`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightPeriod7Sync29.lean#L560-L569)).
- In the actual evolution $u(\mathrm{empty})$, however, defects at $s \ge 153$ arrive continually; because the lower causal edge of each new defect travels to $t = 0$ at speed $\Delta t / \Delta k = -1$ ($k = 2s + 2$) faster than the upper healing front ($\Delta t / \Delta k \approx -0.187$), the post-crystal defect wedges overlap for all $k \ge 308$.

### 4.3 Candidate Control Invariants Rejected by Explicit Counterexamples on $\Psi(\mathrm{empty})$

| Proposed Invariant (True for $\Theta(\neg\widehat u)$ on $k \ge 7$) | Status on $\Psi(\mathrm{empty})$ | First Computed Counterexample |
|---|---|---|
| **I1. White-cell run length $\le 7$** (black-to-black spacing $\le 8$) | **REJECTED** | $8$ consecutive white cells at $k \in [559, 566]$ (between blacks at $558$ and $567$, spacing $9$); $10$ consecutive white cells at $k \in [3699, 3708]$ (between blacks at $3698$ and $3709$, spacing $11$). |
| **I2. Spatial periodicity $K = 728$ for $k \ge 7$** | **REJECTED** | Fails at $k = 7 \to 735$: $\Psi(\mathrm{empty})(7) = 1 \neq 0 = \Psi(\mathrm{empty})(735)$. |
| **I3. Monotone defect-positivity** ($\Psi(\mathrm{empty})(k) \ge \Theta(\neg\widehat u)(k)$ for $k \ge 308$) | **REJECTED** | While $\Psi(\mathrm{empty})(308) = 1 > 0 = \Theta(\neg\widehat u)(308)$, at $k = 313$ we have $\Psi(\mathrm{empty})(313) = 0 < 1 = \Theta(\neg\widehat u)(313)$. |
| **I4. Cumulative black-count dominance** ($\sum_{j=1}^k \Psi(\mathrm{empty})(j) \ge \sum_{j=1}^k \Theta(\neg\widehat u)(j)$) | **REJECTED** | First fails at $k = 596$ ($325$ vs $326$ black cells), and at $k = 599$ ($326$ vs $328$ black cells). |
