# Empty-Right Period-7 Clock Window (`B = 274`), Two-Convention Vacuum Shift Identity, and Defect Wavefront Analysis

## 1. Executive Summary

We independently reproduced, analyzed in Python and Wolfram Language, and certified in Lean 4 ([`EmptyRightClockWindow274.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean)) the period-7 clock window in the empty-right boundary trace

$$u(\mathrm{empty})(s) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(2s + 1, 1).$$

During the independent reproduction in [`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py), a one-line flip of the alternating center phase between the repository's two conventions—`altCol(2s) = false` ([`Rule30PeriodTwo.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean#L219-L220)) vs `altCol(2s) = true` ([`Rule30PeriodTwoCoupled.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean#L34) and [`Rule30PeriodTwoSideways.lean`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean#L63-L67))—revealed a structural identity: **both phase conventions produce the exact same maximal period-7 window $1 \le s \le 145$ ($s_0 = 1, \ell = 151, p = 7$) and the exact same clock margin $B = 274$**, even though they sample distinct binary sequences and reconstruct different positive-depth rows.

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

Therefore:
- Sampling at odd times $2s + 1$ under Convention A (`altCol`) reads the **odd** steps of $\operatorname{drv}(\mathrm{altCol}, \mathrm{empty})$:
  $$u_{\mathrm{even}}(s) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(2s + 1, 1).$$
- Sampling at odd times $2s + 1$ under Convention B (`!altCol`) reads the **even** steps of $\operatorname{drv}(\mathrm{altCol}, \mathrm{empty})$:
  $$u_{\mathrm{odd}}(s) = \operatorname{drv}(\neg\mathrm{altCol}, \mathrm{empty})(2s + 1, 1) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(2s, 1).$$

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
| **Black depths of `Theta(!u)` in $[270, 280]$** | `270, 271, 273, 274, 276, 277, 278, 279, 280` | `271, 272, 275, 276, 277, 280` |

### 2.3 Why Both Conventions Share the Exact Same Window $1 \le s \le 145$

Both $u_{\mathrm{even}}(s)$ and $u_{\mathrm{odd}}(s)$ inherit their period-7 window from a single **full-time period-14 crystal window** at column $p = 1$ of $\operatorname{drv}(\mathrm{altCol}, \mathrm{empty})$ (certified in [`drv_altCol_empty_period14_window_2_291`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/EmptyRightClockWindow274.lean#L204-L212)):

$$\forall t \in [2, 291],\qquad \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t + 14, 1) = \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t, 1).$$

- At the **left boundary**: $t = 1$ fails ($\operatorname{drv}(1, 1) = 1 \neq 0 = \operatorname{drv}(15, 1)$, so $s = 0$ fails for $u_{\mathrm{even}}$), and $t = 0$ fails ($\operatorname{drv}(0, 1) = 0 \neq 1 = \operatorname{drv}(14, 1)$, so $s = 0$ fails for $u_{\mathrm{odd}}$). Starting at $s = 1$ corresponds to $t = 2$ (for $u_{\mathrm{odd}}$) and $t = 3$ (for $u_{\mathrm{even}}$), both inside $[2, 291]$.
- At the **right boundary**: $s = 145$ corresponds to $t = 290 \to 304$ (for $u_{\mathrm{odd}}$) and $t = 291 \to 305$ (for $u_{\mathrm{even}}$), the last two steps before the defect wavefront hits column $p = 1$ at **$t = 306 = 2 \cdot 153$** (breaking $u_{\mathrm{odd}}$ at $s = 146$) and **$t = 307 = 2 \cdot 153 + 1$** (breaking $u_{\mathrm{even}}$ at $s = 146$).

---

## 3. Spacetime Mechanism of the Period-14 Crystal and Its Collapse at $t = 306, 307$

In [`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py), we tracked the defect indicator

$$D(t, p) := \big[\operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t, p) \neq \operatorname{drv}(\mathrm{altCol}, \mathrm{empty})(t - 14, p)\big]$$

across the right half-plane $p \ge 1$:

1. **Spontaneous Near-Wall Crystallization ($t \in [2, 287]$)**:
   Driven by `altCol` at $p = 0$ against the vacuum `empty`, the first $11$ columns ($p \in [1, 11]$) lock into the period-$7 \times 4$ right ether (spatial period $7$, temporal period $4$ on the ether columns, yielding period $\operatorname{lcm}(2, 14) = 14$ across the boundary layer).
2. **Metastable Quasi-Interface at $p \in [11, 18]$ ($t \in [27, 287]$)**:
   While the right light-cone edge advances outward along $p = t$, the **leftmost defect** $\min\{p \ge 1 : D(t, p) = 1\}$ remains pinned in $p \in [11, 18]$ for $260$ consecutive time steps ($t = 27$ through $t = 287$).
3. **Leftward Collapse of the Interface ($t = 287 \to 306$)**:
   At $t = 287$, the interface at $p = 11$ destabilizes and propagates leftward at speed $\approx 1/2$ column per step:
   - $t = 287$: leftmost defect at $p = 11$
   - $t = 295$: leftmost defect at $p = 7$
   - $t = 297$: leftmost defect at $p = 5$
   - $t = 298$: leftmost defect at $p = 4$
   - $t = 302$: leftmost defect at $p = 3$
   - $t = 303$: leftmost defect at $p = 2$
   - **$t = 306$ ($2 \cdot 153$, even)**: leftmost defect reaches **$p = 1$** ($\operatorname{drv}(306, 1) = 1 \neq 0 = \operatorname{drv}(292, 1)$)
   - **$t = 307$ ($2 \cdot 153 + 1$, odd)**: defect persists at **$p = 1$** ($\operatorname{drv}(307, 1) = 0 \neq 1 = \operatorname{drv}(293, 1)$).

---

## 4. Extended Scan Up to $s = 2500$ ($t = 5001$): Finite Plateau at $B = 274$

Scanning all $0 \le s \le 2500$ and all periods $1 \le p \le 250$ in [`probe_empty_right_clock.py`](file:///c:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/subdiag_inversion_20261103_v1/probe_empty_right_clock.py) found **exactly 10 windows** with positive clock margin $B = 2\ell + 2 - 2s_0 - 4p > 0$:

| Rank | Period $p$ | Start $s_0$ | Last $s$ ($s + p \le s_0 + \ell$) | Window Length $\ell$ | Clock Margin $B = 2\ell + 2 - 2s_0 - 4p$ |
|---:|---:|---:|---:|---:|---:|
| 1 | $7$ | $1$ | $145$ | $151$ | **$274$** |
| 2 | $14$ | $1$ | $138$ | $151$ | $246$ |
| 3 | $21$ | $1$ | $131$ | $151$ | $218$ |
| 4 | $28$ | $1$ | $124$ | $151$ | $190$ |
| 5 | $35$ | $1$ | $117$ | $151$ | $162$ |
| 6 | $42$ | $1$ | $110$ | $151$ | $134$ |
| 7 | $49$ | $1$ | $103$ | $151$ | $106$ |
| 8 | $56$ | $1$ | $96$ | $151$ | $78$ |
| 9 | $63$ | $1$ | $89$ | $151$ | $50$ |
| 10 | $70$ | $1$ | $82$ | $151$ | $22$ |

All 10 positive-margin windows are multiples $p = 7k$ ($1 \le k \le 10$) of the **same** initial crystal $[1, 152]$. After $t = 306$, the chaotic interior behind $p = 1$ prevents any subsequent periodic window starting at $s_0 > 1$ from lasting for $\ell > s_0 + 2p - 1$ steps. Thus the direct `free_bits_clock` window mechanism on `u empty` reaches a **finite plateau at $B = 274$**.
