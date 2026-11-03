# Correlation scan — reproducible record (2026-11-03)

## How to reproduce

```powershell
cd scratch\slack_horizon_sharpness_20261103_v1
powershell -NoProfile -ExecutionPolicy Bypass -File .\probe_correlation_scan.ps1
```

Optional: `-Cone 220 -Rows 200 -MaxW 60`. Defaults `-Cone 200 -Rows 188 -MaxW 40` suffice for `t0 ≤ 75, P ≤ 8, K ≤ 16`.

**Calibration gate.** The script computes `cell(14, −3)` and **aborts** unless it is `True` — a value the Lean module proves (`cell_thirteenth_left_subdiag_closed_form_of_ge_three` at `t = 3`). No result is reported before that check passes, because `EC-SIM-CASE` has now produced four false readings in this session.

**Outputs.** `correlation_scan_results.csv` (324 rows, one per configuration) plus the stdout summary. Grid: `t0 ∈ {54,57,60,63,66,75}` × `P ∈ {3..8}` × `K ∈ {2,3,4,5,6,8,10,12,16}`.

**Run of record.** 324 configurations, **0** non-collapsing, empty stderr.

---

## F1. The collapse width is bounded by 9 and depends on `K` alone

| `K` | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| `collapseWidth` min | 1 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 |
| `collapseWidth` max | 6 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 9 |

`collapseWidth ∈ [⌈log₂ K⌉, 9]` for every configuration, across `t0` up to 75 and `P` up to 8 — i.e. `U` up to 195, so `U − 25` up to 170. **The pool collapses at least 161 columns before the horizon the theorems are parameterised by.** This is `EC-HORIZON-DECORATION`, now quantified.

## F2. The split count never falls below the pigeonhole floor

| `K` | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| floor `⌈log₂ K⌉` | 1 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 |
| splits min | 1 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 |
| splits max | 1 | 2 | 3 | 4 | 5 | 6 | 6 | 6 | 6 |

No violation in 324. So `splits ∈ [⌈log₂ K⌉, ⌈log₂ K⌉ + 2]` here: the refinement is within two splits of optimal at every size.

> **QUALIFIED 2026-11-03.** This is **only the counting bound**. Majority retention keeps `≥ ⌈n/2⌉`, so `⌈log₂ K⌉` splits are forced by pigeonhole alone; the observation is that the refinement never needs more than two extra. The external cross-run makes the same point in its own words: "That is only the counting lower bound from majority refinement. It does not explain why collapse happens early." F2 is therefore **not** a fact about Rule 30 — F1's `collapseWidth ≤ 9` is the only bounded observation that is.

## F3. `DeficitS` grows monotonically in `K`, but its minimum is always 0

| `K` | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|---|
| mean `DeficitS` | 3.2 | 5.7 | 8.8 | 11.0 | 15.0 | 21.8 | 23.9 | 32.1 | 41.2 |
| max | 8 | 16 | 24 | 32 | 40 | 49 | 63 | 88 | 98 |
| min | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Roughly `2.5·K` on average, but the minimum is **0 at every `K`** — there is no `K`-forced lower bound on the deficit. Against `P` the trend is weak and non-monotone (means 7.6, 14.1, 17.1, 20.6, 25.3, 23.7 for `P = 3…8`), so `K` dominates.

> **RETRACTED 2026-11-03 — the growth is the baseline, not structure.** Under a uniform survivor, `E[DeficitS] = P(K−1)/2`, i.e. `2.75(K−1)` on this grid. Observed-vs-baseline ratios are **0.97–1.16** for every `K`. See `DEVIATION_TEST.md` §D1. The correct statement is only: *the minimum is 0 at every `K`; the mean tracks the uniform baseline to within 16 %.*

## F4. **The survivor has no positional bias — and this corrects my own claim**

| statement | count (n = 324) |
|---|---|
| survivor = larger of last pair | 152 / 324 = **46.9 %** |
| survivor = smaller of last pair | 172 / 324 = 53.1 % |
| survivor = pool top `U` | 62 / 324 = **19.1 %** |

If the survivor were uniform over the pool, `P(survivor = U) = 1/K`, whose mean over this `K`-set is **20.2 %**. Observed 19.1 %. And 46.9 % vs 50 % for "larger of the pair". Both are indistinguishable from no bias.

**This supersedes `AUDIT.md` §A8 N2.** The "anti-recency, 10/14" reading was a small-sample artifact: at n = 14 the expected count under 50/50 is 7, and 4 is not remarkable. The corrected statement is:

> The survivor's position in the pool carries **no information** — neither recency nor anti-recency. Survivor identity is decided entirely by the seam bits `cell(·, −1), cell(·, −2), …` at the candidate times.

That is a *stronger* negative than the one it replaces: not "the wrong bias" but "no bias at all", so no positional statistic can serve as a proxy.

## What this changes

- **`EC-HORIZON-DECORATION`** — quantified: ≥ 161 columns of slack at the grid's top end; `collapseWidth` is a `K`-only quantity.
- **`EC-RECENCY`** — retired in both directions. No positional statistic is admissible; a survivor law must be stated on seam bits.
- **`H8` (blocked on vocabulary)** — partially unblocked *observationally*: `collapseWidth` and `survivor` are now bounded and well-defined on 324 points. They remain **unproved** in general, so the relational form from §A8 still stands.
- **F3** is a new open question worth stating: mean deficit ≈ `2.5·K` yet min = 0. Any lower bound would have to be conditional, not size-forced.

## Reproducibility hazards, logged rather than fixed silently

`EC-SIM-CASE`, **fourth instance**: hashtable **keys** are case-insensitive as well as variable names. An earlier version of the record literal used both `U` and `u` and PowerShell rejected the file outright:

```
Duplicate keys 'u' are not allowed in hash literals.
```

Properties are now spelled out (`poolTop`, `pairMax`) and the reason is in a comment at the literal. The three earlier instances were `$T`/`$t`, `$W`/`$w`, `$U`/`$u` — two of which produced false results, one a false 14/14 FAIL against a correct table.

`scan_out.txt` and `scan_err.txt` are kept, not deleted. The failing run's stderr is reproduced above; the current `scan_err.txt` is empty (successful run).

## Files in this folder

| file | role |
|---|---|
| `probe_correlation_scan.ps1` | the scan; calibrated, case-safe, self-documenting |
| `correlation_scan_results.csv` | 324-row record |
| `scan_out.txt`, `scan_err.txt` | last run's streams |
| `README.md` | the author's original probe record — **untouched** |
| `AUDIT.md` | independent audit (§A1–A8) |
| `EC_LEDGER.md` | append-only connector ledger |
| `SlackHorizonSharpness.lean` | the Lean probe |
