# The `010` door — first genuine non-iid structure found

Probe: `probe_010_door.py`, depth 400,000. Survivor identical to
`Wolfram-30-Notes/notes/strategy-tests/strategy_tests.py`.

Date: 2026-11-05. `CQ01Empty` unchanged. This is the first door where the data shows structure that
is **not** what a fair coin gives.

## The chain this serves, all kernel-checked

```
recon_row1_010_forces          : row1 K+1..K+3 = 0,1,0  ->  row0[K+4] = true     (0 axioms)
unbounded010_not_rowZeroFinite : Unbounded010 a  ->  ¬RowZeroFinite a W
CQ01Empty_iff_rowZero          : CQ01Empty ↔ ∀W, ¬RowZeroFinite aPsi W
```

So `Unbounded010 aPsi` closes `CQ01Empty`. Open lemma.

## Q1/Q2 — recurrence and gap size: the bounded-gap hope is REFUTED

| depth | occurrences | rate | mean gap | **MAX GAP** | iid `E[max] ≈ ln N/ln(8/7)` |
|---|---|---|---|---|---|
| 114,420 | 14,4xx | — | — | **82** | 87.2 |
| 200,000 | 25,160 | 0.1258 | 7.95 | 82 | 91.4 |
| 400,000 | 50,411 | 0.1260 | 7.93 | 82 | 96.6 |
| **1,000,000** | **125,541** | **0.12554** | **7.9655** | **93** | **103.5** |

Record gaps to 1M:

```
depth     5   gap  2
depth    19   gap 14
depth    50   gap 17
depth   174   gap 25
depth   804   gap 30
depth  1936   gap 44
depth  2591   gap 52
depth  5617   gap 54
depth 10400   gap 64
depth 114420  gap 82
depth 972784  gap 83
depth 993829  gap 93
```

**82 was flat for 285,580 steps, then broke to 83 and then 93.** So:

> **The gap is NOT bounded.** The earlier "82 flat over 285,580 steps" observation was a plateau, not a
> ceiling. The hypothesis that a uniform gap bound could be exhibited empirically is **refuted at depth
> 1,000,000.**

And the tail tracks the iid prediction (93 observed vs 103.5 expected at `N = 10⁶`), so the large-gap
behaviour is consistent with a fair coin — the same conclusion as everything else in this project.

**Consequence for the route:** `Unbounded010` needs *infinitely many* occurrences, not bounded gaps.
The data is consistent with infinitely many (rate stable at 0.1255, 125,541 occurrences, no sign of
drying up). But the data gives **no** empirical lever: bounded gaps would have been one, and they are
gone.

## Q3 — the structure that IS real, and now kernel-checked

Gap distribution vs `geometric(1/8)`:

| gap | observed | iid | ratio |
|---|---|---|---|
| **1** | **0.00000** | 0.12500 | **0.000** |
| **2** | **0.25269** | 0.10938 | **2.310** |
| 3 | 0.12375 | 0.09570 | 1.293 |
| 5 | 0.06231 | 0.07327 | 0.850 |
| 8 | 0.04785 | 0.04909 | 0.975 |
| 13 | 0.02482 | 0.02518 | 0.986 |
| 21 | 0.00843 | 0.00865 | 0.975 |

**Gap 1 never occurs, and gap 2 occurs 2.31× too often.** Both are arithmetic, not statistics:

> `010` at `K` requires `row1[K+2] = 1`. `010` at `K+1` requires `row1[K+2] = 0`.
> **Contradiction — the gap is always ≥ 2.**

> Gap 2 means `010` at `K` and at `K+2`, i.e. `row1[K+1..K+5] = 0,1,0,1,0` — the overlapping word
> `01010`. Adjacent `010`s must overlap, so their occurrences are **not independent** and the iid
> geometric law cannot hold at small gaps.

### `GapTwo.lean` — the first fact, in the kernel

```lean
def Occ10 (a : Nat → Bool) (K : Nat) : Prop :=
  recon a (K + 1) 1 = false ∧ recon a (K + 2) 1 = true ∧ recon a (K + 3) 1 = false

theorem not_occ10_succ (a : Nat → Bool) (K : Nat) :
    ¬ (Occ10 a K ∧ Occ10 a (K + 1))                 -- [propext, Quot.sound]

theorem occ10_gap_ne_one (a : Nat → Bool) (K : Nat)
    (hK : Occ10 a K) (hK1 : Occ10 a (K + 1)) : False :=
  not_occ10_succ a K ⟨hK, hK1⟩                      -- [propext, Quot.sound]
```

Two lines, no `hcenter`, no band agreement, no pool. **This is the first kernel-checked structural
fact about the `010` gap sequence as opposed to its distribution**, and it is a fact a fair coin does
**not** satisfy.

Long-run gap autocorrelation is null (`|C(h)| < 0.005` for `h ≤ 34` at noise 0.00445), so the
structure is confined to **small gaps** — exactly where the arithmetic operates.

## The forcing check, as a calibration

```
occurrences whose forced cell row0[K+4] is NOT black:  0
```

The kernel-checked lemma `recon_row1_010_forces` says this must be 0. Measured 0. The probe's
conventions therefore match the Lean statement, which is the same calibration discipline that has
caught every earlier false start.

## How much of row0 does this explain?

```
row0 black 200,187      forced by some 010:  50,411  =  25.2 %
```

**74.8 % of black cells have no `010` behind them.** The only other minimal fixed-forcing window up
to length 8 is `011110 → K+7` (from the earlier exhaustive T1 table), which is much rarer. So `010`
alone cannot prove `B(N) → ∞` even if `Unbounded010` were settled — a second mechanism is needed for
the remaining three quarters.

## What this changes

| hypothesis | status |
|---|---|
| `010` gaps are iid geometric | **REFUTED** — gap 1 impossible, gap 2 at 2.30× |
| a structural constraint on `010` gaps exists | **YES — proved in Lean** (`not_occ10_succ`) |
| the max gap is bounded | **REFUTED at depth 1,000,000** — 82 → 83 → 93 |
| `Unbounded010 aPsi` | **still open**, and the data supplies no lever |

## The honest position on this door

The `010` route is the only one with a kernel-checked forcing lemma (`recon_row1_010_forces`, 0 axioms)
and a kernel-checked gap constraint (`not_occ10_succ`). What it does **not** have is a reason to
believe the gaps are bounded, and the deeper run actively refutes that hope.

So the remaining obligation is exactly as stated and nothing weaker:

> **`Unbounded010 aPsi`** — infinitely many `010` occurrences.

A proof of that cannot come from measuring gaps, because the gaps behave like a fair coin's. It would
have to come from a **recurrence argument about `row1` itself** — the same kind of statement as
`nine_black` in `Rule30BlackRuns`, which forces structure from a *hypothesis about a run* rather than
from statistics.

Note also that `010` explains only **25.2 %** of row-0 black cells. Even a complete proof of
`Unbounded010` would leave three quarters of the black cells needing a second mechanism.

## What to try next on this door

1. **Strengthen the kernel side, not the statistics.** `not_occ10_succ` says gap `≠ 1`. The next
   structural question is whether there is any *forbidden gap above 2*: is `gap = 3` possible? `gap = 4`?
   A finite enumeration of `010`-to-`010` transition words in `row1` would settle which gaps are
   admissible, and any permanently forbidden gap shrinks the problem.
2. **Ask what forces `row1` to keep producing `1`s.** `010` needs a `1` at `K+2`. By
   `right_black_forces_next` (kernel-checked), a black `row1` cell pins the next value. So the real
   question is whether `row1`'s black cells can ever stop — which is `CQ01Empty_of_row1Black_aPsi`, and
   the strategy note's `G` result says that route **is** `CQ01Empty` except for the black-tail case.
3. **Accept the loop.** This door keeps returning to the same statement. That is not a defect in the
   probing; it is the shape of the problem: every sufficient condition found so far is equivalent to the
   goal or stronger than it.

## Status

- **`CQ01Empty` unchanged.** Open: `Unbounded010` for `aPsi` or the gate driver.
- `EC-010-GAP2` — `gap ≥ 2` always, `gap = 2 ⟺ 01010`. **Proved** in Lean; refutes any iid gap model.
- `EC-010-BOUNDED` — the bounded-gap hypothesis is **refuted** at depth 1,000,000 (82 → 93).
- `GapTwo.lean` in `scratch/subdiag_inversion_20261103_v1/`.
- Probes, `deep1m.txt` and this report in `scratch/survivor_counting_20261105_v1/`.
- **`gap ≥ 2` is the first measured-and-proved quantity in the project that a fair coin does not
  satisfy.** It is small, but it is real, it is kernel-checked, and it is the kind of thing that
  compounds.