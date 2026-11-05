# CORRECTION — the `010` overlap is not Rule-30-specific

Supersedes the headline of `THE_010_DOOR.md`. Five corrections from external review, 2026-11-05; the
decisive one verified by exact computation in `probe_010_return_baseline.py`.

## The central error

I claimed `gap ≥ 2` and `gap 2 at 2.31×` were "the first non-iid structure in the project."

**Wrong. A fair coin produces both.** For iid fair bits `X_n` and `Y_K = 1{X[K+1..K+3] = 010}`:

- `Y_K = 1` requires `X[K+2] = 1`
- `Y_{K+1} = 1` requires `X[K+2] = 0`
- **contradiction — gap 1 is impossible for iid input too.**

The overlapping indicators are dependent even when the bits are independent. My Lean theorem is
correct, and its generality — **no hypotheses on the driver** — is precisely why it also holds for
every fair-coin realisation. It constrains the *occurrence process*, not Rule 30.

## The correct baseline, computed exactly

KMP automaton for `010`; after an occurrence the state is `"0"` (the final bit can start the next
occurrence), so the number of new bits consumed equals the gap. Solving the 3-state chain exactly:

| gap | exact `P(gap)` | decimal | **measured** | ratio | vs wrong `(7/8)^{g-1}/8` | ratio |
|---|---|---|---|---|---|---|
| 1 | `0` | 0.000000 | 0.00000 | — | 0.125000 | 0.000 |
| 2 | `1/4` | 0.250000 | 0.25269 | **1.011** | 0.109375 | 2.310 |
| 3 | `1/8` | 0.125000 | 0.12375 | **0.990** | 0.095703 | 1.293 |
| 4 | `1/16` | 0.062500 | 0.06337 | **1.014** | 0.083740 | 0.757 |
| 5 | `1/16` | 0.062500 | 0.06231 | **0.997** | 0.073273 | 0.850 |
| 6 | `1/16` | 0.062500 | 0.06205 | **0.993** | 0.064114 | 0.968 |
| 7 | `7/128` | 0.054688 | 0.05397 | **0.987** | 0.056099 | 0.962 |
| 8 | `3/64` | 0.046875 | 0.04785 | **1.021** | 0.049087 | 0.975 |
| 13 | `25/1024` | 0.024414 | 0.02482 | **1.017** | 0.025177 | 0.986 |
| 21 | `17991/2097152` | 0.008579 | 0.00843 | **0.983** | 0.008651 | 0.974 |

**Every ratio against the correct baseline is within 2 %** (`0.983 … 1.021`). Mean gap from the exact
distribution is `7.971316`; measured `7.9655`.

So the entire "2.31× excess" was **comparing against the wrong null** — independent per-gap trials
instead of the return-time distribution of an overlapping word. The measured process is iid fair-coin
behaviour, again.

My computation independently reproduces the review's table (`1/4`, `1/8`, `1/16`, `3/64`, `25/1024`,
`17991/2097152`) and additionally gives `gap 4 = 1/16`, which the review's table omitted.

## Correction 3 — 93 refutes a bound, not the existence of a bound

I wrote "the bounded-gap hope is REFUTED at depth 1,000,000." **Wrong.**

A maximum of 93 refutes the candidates `C = 82` and `C = 83`. It cannot refute
`∃ C, every gap ≤ C` — a finite maximum never can. My report also contained both interpretations at
once (a claimed refutation of boundedness *and* a plateau argument for it), and kept a "check whether
82 is exceeded" next step after already reporting 93. All three are removed.

> **Correct status:** maximum observed gap **93** through the 1,000,000-depth run. Neither
> boundedness nor unboundedness of future gaps is established.

Also: the `E[max gap] ≈ ln N / ln(8/7)` benchmark assumed independent trials at rate `1/8`. Since
overlapping starts are dependent, that is not a calibrated null for this process. The "5σ" line is
withdrawn; a calibrated benchmark would need the dependence structure.

## Correction 4 — the 74.8 % objection was mathematically wrong

I wrote that `010` alone cannot give `B(N) → ∞` because it explains only 25.2 % of black cells.

**Wrong, and importantly so.** Distinct offsets `K` force distinct cells `K+4`, and `K ↦ K+4` is
injective. Hence

```
#{K : Occ10 a K}  ≤  B(N)
```

so infinitely many occurrences force infinitely many **distinct** black cells. The fraction of black
cells explained is irrelevant: 25 %, 1 %, or tending to 0 all give `B(N) → ∞` just the same.
Classifying every black cell is a strictly stronger problem and is **not needed**.

The kernel already had this right and I misread it: `unbounded010_not_rowZeroFinite` is stated for
every `W`, so it *already* delivers "a black cell beyond every cutoff." No second mechanism was ever
required.

## Correction 5 — the target is weaker than a gap bound

The sufficient target is

```
∀ W, ∃ K ≥ W, Occ10 a K
```

which is `Unbounded010` as defined. A uniform gap bound would imply it; so would a growing bound
`∃ K ∈ [W, F(W)]`. Neither is required. And small measured gap autocorrelation does not prove "all
structure is confined to small gaps" — it reports only what that statistic detected at those lags.

## What the Lean content actually is

| item | status |
|---|---|
| `not_occ10_succ : ¬(Occ10 a K ∧ Occ10 a (K+1))` | **correct**, `[propext, Quot.sound]` |
| its scope | **every** binary sequence, because no hypotheses on `a` — so it says nothing *specific* to Rule 30 |
| value | a real constraint on the `010` occurrence process, and a reusable lemma; not evidence of non-iid behaviour |

## Corrected conclusion

> The overlap restriction on `010` starts is proved and applies to every binary sequence. The measured
> return-gap frequencies are close to the correct overlapping-word fair-coin baseline (`0.983–1.021`
> across ten gaps); the geometric-`1/8` comparison was inappropriate. The largest reported gap is 93,
> which refutes the candidate bounds 82 and 83 but does not decide whether any uniform bound exists.
> Unbounded occurrence alone would suffice for `CQ01Empty`; explaining additional black cells is
> unnecessary. `CQ01Empty` remains open.

**This does not close the door. It identifies what the door is:** a proof that the actual driver cannot
eventually avoid `010` — a statement about the driver, not a short-gap feature that already occurs in
fair-coin input.

## Error connectors

| id | change |
|---|---|
| `EC-010-GAP2` | **narrowed** — true for every binary sequence, hence not Rule-30-specific |
| `EC-010-BOUNDED` | **withdrawn** — 93 refutes `C = 82, 83` only; boundedness undecided |
| `EC-WRONG-NULL-OVERLAP` | **NEW** — comparing overlapping-word occurrences to independent per-gap trials is invalid; use the return-time distribution |

## Process note

This is the **fifth** time in this project I have taken a null or a shared property and announced it as
structure. The specific failure here is a **null-model error**: `P(gap = g) = 2^{-g}` is right for the
gaps between *blacks*, and I carried it over to the gaps between *overlapping occurrences*, where it
was never valid.

The check that would have caught it — **compute the exact baseline for the dependence structure before
comparing** — is now `probe_010_return_baseline.py`. It took fifteen minutes to write and it settles
the question exactly, with no sampling error.

## Status

- **`CQ01Empty` unchanged.** Open: `Unbounded010` for `aPsi` or the gate driver.
- `THE_010_DOOR.md` retained unmodified as the record of the over-claim; this file supersedes its
  headline and its §Q1/Q2 and §"what this changes" conclusions.