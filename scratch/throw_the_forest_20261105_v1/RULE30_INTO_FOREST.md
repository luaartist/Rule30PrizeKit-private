# Rule 30 into the forest — watching the initial implications

Probes: `feed_rule30_to_forest.py`, `watch_implications.py`. Model: `grok_400_trees.py` (400 trees,
407,928 leaves, 33,570 distinct leaf values). Horizon 1,200 Rule 30 rows.

Date: 2026-11-05. Nothing here bears on `CQ01Empty`.

## First: I caught my own detector being wrong

The first S3 run reported **"393 of 400 trees have period 1, onset 0"** — i.e. almost all constant.
That directly contradicted S1's "90.6 % of trees change every step." The detector was broken: it
recorded a repeat at the *first* recurrence, so `v[0] == v[1]` was reported as "period 1" — true 50 %
of the time by chance for any non-periodic sequence.

The corrected detector requires `v[t+p] == v[t]` for **all** `t ≥ onset`, with two full periods
verified. That changed the answer completely; the corrected numbers are below. This is
`EC-WRONG-NULL-OVERLAP`'s cousin: **a detector that reports a statistic without checking the property
it names.**

## What actually happens when Rule 30 goes in

### S1 — the forest is fully active

```
mean 362.5 of 400 trees change leaf per row  (90.6 %),  min 50  max 398
trees that NEVER change over 1200 rows:      0
```

Contrast with the degenerate experiment: feeding *synthetic* 1–3-feature sweeps gave **3 distinct
values and period 1 in ≤ 2 steps**. Real Rule 30 data drives all 400 trees. The forest does not
collapse when the input is real.

### S3 — corrected: essentially nothing settles

```
trees with a verified eventual period within 1200 rows : 28 / 400
trees with NO verified period                         : 372 / 400
onset of the 28: min 1194, median 1198, max 1198
periods: 26 have period 1, 2 have period 2
```

The 28 are **tail artifacts** — onsets of 1194–1198 in a 1,200-row window mean only the final few
values repeat, which the "two full periods" condition can only satisfy at the very end. Honest reading:

> **No tree's leaf sequence settles over 1,200 consecutive Rule 30 rows.** 372/400 fail outright; the
> remaining 28 are boundary effects of the verification window.

### Ensemble level

```
distinct outputs: 1200 / 1200          range [1.039986, 1.709150]
```

Every one of the 1,200 rows gives a distinct ensemble value. No repetition at all.

### S2 — the density correlation is unstable, not a relationship

```
window  t 0..199     corr(density) -0.4683   corr(centre) -0.0459
        t 200..399   corr(density) -0.1747   corr(centre) -0.0214
        t 400..599   corr(density) -0.0702   corr(centre) -0.0680
        t 600..799   corr(density) -0.2629   corr(centre) +0.0815
        t 800..999   corr(density) -0.2589   corr(centre) -0.0194
        t 1000..1199 corr(density) -0.1184   corr(centre) -0.0589
overall:                             -0.2691                 -0.0188
```

The striking `-0.4683` from the first window **does not hold**: it falls to `-0.07` by the third and
swings between `-0.07` and `-0.47`. Overall `-0.27`. A 200-row window has standard error near
`1/√200 ≈ 0.07`, so the windows are mutually inconsistent — a fluctuating weak correlation, not a law.

**Correlation with the centre value is `-0.019` overall** — indistinguishable from zero. The forest,
asked about a 100-cell window, learns nothing about the centre cell.

## The structural fact worth keeping

The ensemble's output is a mean of 400 piecewise-constant functions, so **its image is finite** —
bounded by the 33,570 distinct leaf values. Therefore:

> **The forest's readout of Rule 30 is *provably* eventually periodic**, by pigeonhole, with no need to
> know anything about Rule 30.

But the bound is `≤ 33,570` states, and 1,200 observed steps produced 1,200 distinct values. The period
bound is roughly 28× larger than any horizon measured here. **Eventual periodicity is provable and
unobservable at the same time.**

That is not a curiosity — it is the same shape as every blocked argument in this project. `§1q` showed
the pool machinery's conclusion was content-free; `§1t` showed the rigidity threshold grows with
position; `EC-BOUNDED-NOT-FINITE` showed DynaFlux's bounded-continuous state gives no pigeonhole. Here
the state is genuinely finite and the pigeonhole genuinely applies — **and it still tells you nothing
usable**, because the bound dwarfs the scale.

## What this does *not* give

The tempting move is: "the forest's output shows no period in 1,200 rows, therefore Rule 30's centre
isn't periodic." **Invalid.** Two concrete reasons:

1. **1,200 steps is far below the 33,570-state bound.** No repetition is exactly what is expected.
2. **The readout is not a function of the centre alone.** If the centre column were `P`-periodic, the
   forest's input window — 100 cells of the row — would still not be periodic, because by
   `Rule30Jen` / `Rule30DrivenLeft` the neighbouring columns are not determined by the centre. So centre
   periodicity does **not** imply readout periodicity, and readout non-periodicity therefore does not
   imply centre non-periodicity. **No contrapositive exists.**

So the forest is a **lens, not a lever**: it renders Rule 30's row activity legibly and shows no
settling, but it cannot be part of a proof.

## The initial implications, stated plainly

1. **Real data revives the forest completely** — 0/400 trees static, 90.6 % changing per step. The
   earlier degeneracy was an artifact of varying only 1–3 features, not a property of the model.
2. **Nothing settles** — no tree's output, and not the ensemble's, repeats across 1,200 rows.
3. **The forest reads row density weakly and unstably, and ignores the centre** — `-0.27` overall for
   density, `-0.02` for centre.
4. **A finite-image system can be provably periodic and practically unmeasurable** — the same shape as
   every failed argument in this repository.

## Status

- **No change to `CQ01Empty`.**
- Probes and outputs: `feed_rule30_to_forest.py`, `watch_implications.py`, `feed_out.txt`,
  `watch_out.txt`. The 93.7 MB model copy is gitignored here.
- `EC-FIRST-REPEAT-NOT-PERIOD` — **NEW**: a first-recurrence detector is not a period detector. Require
  `v[t+p] == v[t]` for all `t ≥ onset` before reporting a period.
- `EC-READOUT-NOT-LEVER` — **NEW**: a functional of a window of the diagram cannot transfer
  non-periodicity back to the centre column, because centre periodicity does not make the window
  periodic (Jen). No contrapositive.