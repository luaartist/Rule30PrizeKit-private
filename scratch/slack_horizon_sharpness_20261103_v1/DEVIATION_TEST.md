# Uniform-baseline deviation test — reproducible record (2026-11-03)

## How to reproduce

```powershell
cd scratch\slack_horizon_sharpness_20261103_v1
powershell -NoProfile -ExecutionPolicy Bypass -File .\probe_uniform_baseline_deviation.ps1
```

Calibration gate: aborts unless `cell(14,−3) = True` (module-proved). Outputs `uniform_baseline_results.csv` plus the stdout summary. Same 324-configuration grid as `correlation_scan_results.csv`. Run of record: **324 configurations, all with a surviving singleton, empty stderr.**

## The baseline

If the survivor is uniform over `{t0, t0+P, …, t0+(K−1)P}` then

```
E[DeficitS] = P·(K−1)/2      →  across P = 3…8 equally weighted:  2.75·(K−1)
E[r]        = 0.5           where r = (survivor − t0) / (P·(K−1)) ∈ [0,1]
```

and two **discrete** corrections that matter more than they look:

- the decile baseline is **not** `n/10` — a uniform rank on `K` points puts `⌈0.1(K−1)⌉/K` into bin 0, mean ≈ 0.219 over this `K`-set, not 0.1;
- the sd baseline is **not** `1/√12 = 0.2887` — for a discrete uniform rank the variance is `(K+1)/(12(K−1))`, and the mixture over this grid gives **0.3650**.

## D1. `DeficitS` vs `2.75·(K−1)` — no deviation

| `K` | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| observed mean | 3.19 | 5.67 | 8.75 | 11.00 | 14.97 | 21.83 | 23.94 | 32.06 | 41.22 |
| baseline | 2.75 | 5.50 | 8.25 | 11.00 | 13.75 | 19.25 | 24.75 | 30.25 | 41.25 |
| **ratio** | 1.16 | 1.03 | 1.06 | 1.00 | 1.09 | 1.13 | 0.97 | 1.06 | 1.00 |

Ratios span **0.97–1.16**. So the growth of `DeficitS` with `K`, and its minimum of 0, are the uniform baseline — not a signal. `CORRELATION_SCAN.md` §F3 described this as "mean deficit ≈ 2.5·K" as though it were structure; **that reading is retracted.**

## D2, D3, D4 — no deviation once the discrete baseline is used

```
D2  mean r = 0.4761   vs 0.5000
    sd     = 0.3737   vs 0.3650   (discrete mixture)

D3  bin        obs   exp(discrete)   ratio
    [0.0,0.1)   84      70.8          1.19
    [0.1,0.2)   16      13.4          1.20
    [0.2,0.3)   23      28.8          0.80
    [0.3,0.4)   17      17.9          0.95
    [0.4,0.5)   20      21.6          0.93
    [0.5,0.6)   27      32.6          0.83
    [0.6,0.7)   25      26.1          0.96
    [0.7,0.8)   26      20.6          1.27
    [0.8,0.9)   21      21.6          0.97
    [0.9,1.0)   65      70.8          0.92

D4  survivor = pool top      62/324 = 19.1 %   baseline 20.2 %
    rank = 0                 77            baseline 65.6
    rank = K−1               62            baseline 65.6
    either endpoint          139/324 = 42.9 %   baseline 40.5 %
```

All bin ratios lie in **0.80–1.27** at 13–71 counts per bin. Nothing survives.

## D5. The one candidate deviation: dependence on `t0`

```
mean r by t0:  54 → 0.6067   57 → 0.4959   60 → 0.3003
               63 → 0.5449   66 → 0.5030   75 → 0.4058
mean r by P:    3 → 0.5160    4 → 0.4261    5 → 0.5075
                6 → 0.5220    7 → 0.4227    8 → 0.4623
```

`t0` swings the mean rank from **0.3003 to 0.6067**. If one pretends the 54 configs in each group are independent, the group-mean sd is `0.365/√54 ≈ 0.0497`, putting `t0 = 60` about **4σ low** and `t0 = 54` about **2σ high**. `P` shows nothing comparable (range 0.42–0.52, ≈ 1.6σ).

**They are not independent**, though — every configuration is read off the same spacetime diagram — so no p-value is meaningful. This is a deviation worth *investigating*, not a finding.

And it points somewhere specific: the survivor's position depends on **absolute time**, which is what "the survivor is decided by the seam bits" predicts and what "the survivor is decided by pool geometry" forbids.

## Two baseline errors I made and corrected — both would have shipped

| phantom deviation | cause | corrected |
|---|---|---|
| "rank is U-shaped / boundary-seeking, extremes 2.6× and 2.0× over" | compared a **discrete** uniform rank against `n/10`, a continuous baseline. Bin 0's true baseline is 70.8, not 32.4 | ratios 1.19 and 0.92 |
| "over-dispersed: sd 0.3737 vs 0.2887" | used `1/√12`, the continuous-uniform sd, for a discrete rank | true baseline 0.3650; observed 0.3737 |

Both are the same mistake in two costumes: **using a continuous baseline for a discrete distribution.** `EC-BASELINE-MISMATCH`, logged in `EC_LEDGER.md`.

## What this establishes, and what it does not

**Establishes.** The aggregate statistics `DeficitS`, the rank distribution, and the endpoint frequencies are all consistent with a uniform survivor position. So — as the review warned — **they cannot be offered as evidence of structure in either direction**, and my earlier "growth like 2.5K" and "boundary-seeking" readings are both withdrawn.

**Does not establish** that the survivor position carries no information. Matching marginals is not independence, and the `t0` dependence in D5 is direct evidence against "position is uninformative" as a blanket claim. The correct statement remains the narrow one: *the survivor shows no bias in rank, but it does vary with absolute time, so any survivor law must be stated on the seam bits.*

## Tooling failures in this probe (both mine)

1. **`Measure` is a built-in alias** for `Measure-Object`, and aliases outrank functions in PowerShell command resolution — so `function Measure` was never called and the first run reported 0 configurations. Renamed `MeasurePoolDev`. `EC-ALIAS-COLLISION`.
2. **`Measure-Object -StandardDeviation` is PowerShell 7+**; this host is 5.1. Replaced with a manual variance accumulation.

`dev_out.txt` / `dev_err.txt` kept from the final run.

---

## Cross-check against the external Python run (2026-11-03)

A separate implementation (pure Python 3, run outside this repo) reached the same conclusion by a different route and added two things this probe did not test.

**Agreement on the aggregates.** On 1,228 configurations it found raw Spearman correlations of `+0.541` (K), `+0.503` (splits), `+0.370` (width), all `p = 0.0005` — which collapse to `−0.013`, `+0.001`, `+0.009` once normalised for the built-in range `deficitS_idx ∈ [0, K−1]`. Within each fixed `K`, all twelve remaining correlations satisfy `|ρ| ≤ 0.054`, `p ≥ 0.28`. That is the same verdict as §D1–D3 here: no aggregate signal.

**The iid null, which this probe lacked.** Substituting fair coin flips for the Rule 30 bits puts every observed correlation inside the 95 % band (`p = 0.38 / 0.81 / 0.85`) and leaves **0/14** rows outside their own per-row band. The pool refinement on the real orbit cannot be distinguished from the same refinement on iid bits.

**Per-K uniformity, which is finer than D3's pooled histogram.** χ² `p = 0.25` (K=4), `0.96` (K=8), `0.092` (K=16). The K=16 group leans mildly toward the top of the pool (mean index 6.77 vs uniform 7.5) but sits **below** the logging threshold. It needs a rerun on disjoint time windows before anyone treats it as a deviation — the 1,228 configurations share Rule 30 cells, so the p-values are optimistic.

**What this does to D5.** The `t0` dependence I flagged (mean `r` from 0.3003 to 0.6067) is not contradicted, but the external run found the 14-row `t0` Spearman to have the *opposite sign* to the grid's `−0.02…−0.03`. So D5's reading is a small-sample sign instability, logged as `EC-SIGNFLIP`, not a signal. My "tracks absolute time" sentence is downgraded from *target* to *unresolved*.

**And the result this probe missed entirely:** the tie rule changes the survivor in **14/14 rows** (`EC-TIE-OPERATOR`). Both probes fix the convention, so neither saw it; flipping it moves every answer.
