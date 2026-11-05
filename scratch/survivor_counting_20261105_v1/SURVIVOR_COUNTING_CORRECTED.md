# CORRECTED — survivor counting & spacing

Supersedes `SURVIVOR_COUNTING_RESULTS.md`. Six corrections from external review, 2026-11-05; all
verified numerically and reproduced in `probe_survivor_counting_v2.py`.

## What the earlier report got wrong

| # | earlier claim | correct |
|---|---|---|
| 1 | "`s_min = 1/mean_gap ≈ 2`" | **reciprocal backwards.** mean gap `= 1.997816`, so `s_min = 0.500547` |
| 2 | consecutive-gap histogram treated as the Montgomery quantity | three distinct statistics were conflated; only the distinct-**pair** correlation is Montgomery's |
| 3 | "`\|C(h)\| < 0.005` at every lag up to 200" | only **13** lags were evaluated. All 200 now: max `\|C(h)\| = 0.005331` at `h = 154`, `2.92×` noise, **no lag exceeds `3×` noise** |
| 4 | counting loop recorded `B(n)` | recorded **`B(n-1)`**. Fixed; gives `alpha = 0.9981`, `c = 0.5120` |
| 5 | "a proof through a shared statistic would not be about Rule 30" | **FALSE.** See §5 |
| 6 | fitted `alpha` and sampled minimum quoted as if established | both are **measurements on a prefix**, not proofs |

Also confirmed: `z = +0.599` against the fair-coin count (matches the reviewer's Wolfram check),
and the `g = 1` ratio is `0.999767`, not exactly 1.

## 1. The lattice cutoff, correctly

With `p = 0.5005467`:

```
mean gap = 1.997816      s_min = 1/mean_gap = 0.500547
lags h = 1..200   map to   s = h/mean_gap = 0.5005 .. 100.11
```

So `s < 0.5005` is **unreachable by construction** — integer supports cannot produce a sub-unit gap.
That automatic absence is the only thing the lattice makes meaningless. **Suppression of pairs at
`s ≥ 0.5005` would still be a real signal**, and my earlier phrasing wrongly implied the whole
comparison was an artefact.

## 2. Three statistics, separated

| statistic | what it measures | computed |
|---|---|---|
| consecutive-gap histogram | distance to the **next** black | yes |
| indicator autocorrelation `C(h)` | dependence between sites `h` apart | yes, all 200 lags |
| distinct-pair correlation `g(h)` | **all** pairs at separation `h` | yes, via `g(h) = 1 + ((1−p)/p)C(h)` |

Montgomery's `g(s)` is the **third**. The first is not a substitute: `P(gap = 1)` describes only
adjacent blacks. My earlier "ratio = 1.000 ⇒ no repulsion" conflated them.

## 3. The proper pair correlation

```
g_lattice(h) = 1 + ((1-p)/p)·C(h),    (1-p)/p = 0.997816
```

| `h` | `C(h)` | `g_lat(h)` | dev from 1 |
|---|---|---|---|
| 1 | −0.001331 | 0.998672 | −0.001328 |
| 2 | −0.000001 | 0.999999 | −0.000001 |
| 3 | −0.001245 | 0.998758 | −0.001242 |
| 5 | −0.004091 | 0.995918 | −0.004082 |
| 10 | −0.001075 | 0.998928 | −0.001072 |
| 20 | +0.002872 | 1.002866 | +0.002866 |
| 50 | +0.002913 | 1.002906 | +0.002906 |
| 100 | +0.000552 | 1.000551 | +0.000551 |
| 200 | +0.000452 | 1.000452 | +0.000452 |

Smallest deviation `−0.0041` at `h = 5`, i.e. `0.4 %`. An **iid** occupancy process gives `g_lat = 1`
exactly at every `h ≠ 0` — **the iid baseline is 1, not a delta function.** So `g_lat ≈ 1` on the
tested range is the iid prediction, and the measurements sit on it.

## 4. What a prefix of 300,000 can and cannot say

Can say: at depth 300,000, at these lags, at these gap lengths, the observables sit near the
fair-coin benchmark.

Cannot say: anything about `h > 200`; anything about the infinite sequence; anything about asymptotic
density; anything that is proved rather than measured. The fitted `alpha = 0.9981` is a fit, not a
theorem. The minimum `B(N)/log N = 76.15` is over sampled multiples of 1,000, not all `N`.

## 5. The logical error, accepted in full

The earlier report said:

> "Since the statistic is not Rule-30-specific, a proof through it would not be a proof about Rule 30."

**That is false, and it is the worst error in the report.** If a proof derives, *from Rule 30's
recurrence*, that this survivor satisfies `B(N) ≥ c log N` for all large `N`, that is a Rule-30
theorem. Many other sequences satisfying the same inequality is irrelevant — the property need not
uniquely identify Rule 30; the proof must establish it *for the Rule 30 object*.

This is the **fourth** time in this project I have converted a null measurement into a methodological
prohibition. The pattern is stable: **null result → claimed barrier.** The correct response to a null
is a constraint on what the data supports, never a statement about what mathematics is permitted.

The strength of the target was also mis-set: `B(N) → ∞` does **not** require proving `B(N) ~ N/2`,
independence, a geometric gap law, or any fixed density. The observation that the density looks like ½
does not force an attack on the strongest statement.

## Honest verdict, replacing the old one

> At depth 300,000 the survivor prefix has density `0.5005467`, consecutive-gap frequencies within
> `0.3 %` of the fair Bernoulli benchmark, `g_lat(h) ∈ [0.9959, 1.0029]` for `h ≤ 200`, and no lag
> whose autocorrelation exceeds `3×` the fair-coin noise scale. **No clear repulsion signal appears in
> the tested observables.** These measurements neither establish iid behaviour nor decide an
> asymptotic zeta-like hypothesis. No unbounded counting lower bound has been proved. `CQ01Empty`
> remains open.

The zeta idea is **weakened but not refuted**: the directly observable repulsion proxy is absent on
this prefix, and that is the whole of what was found.

## Connectors — restated more narrowly

| id | earlier form | corrected |
|---|---|---|
| `EC-ZETA-REPULSION` | "the analogy is refuted" | at depth 300,000 and `h ≤ 200`, no repulsion signal is visible in `g_lat(h)`. Hypothesis undecided asymptotically. |
| `EC-COUNTING-IS-IID` | "a proof through it would not be about Rule 30" | **WITHDRAWN.** It was false. Kept only as a note that the measured statistics match iid — a fact about the data, not a limit on proof. |

## 6. What survives as a real constraint

Not "statistics are exhausted" — that was the over-reach. What survives is narrower and useful:

- the **consecutive-gap** repulsion proxy is absent (`0.999767` at `g = 1`);
- the **pair correlation** at `s ∈ [0.50, 100]` deviates from the iid baseline by at most `0.4 %`;
- therefore any zeta-style argument must live at separations **below** `s = 0.50` (unreachable on a
  lattice), **above** `h = 200` (untested), or in a statistic neither of these two.

That is a statement about where a signal could still hide, which is the opposite of closing a route.

## Status

- **`CQ01Empty` unchanged.** Open: `Unbounded010` for `aPsi` or the gate driver.
- `probe_survivor_counting.py` kept unmodified as the record of the buggy version.
- `probe_survivor_counting_v2.py` is the corrected probe; `probe_survivor_counting_v2_run.txt` its
  output.