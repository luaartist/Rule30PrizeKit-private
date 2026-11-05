# Throw the forest — four experiments, and the forest is degenerate

Probe: `throw_the_forest_v2.py` (v1 had a path bug and checked instead of reporting; kept for the
record). Model: `springboard/models/grok_400_trees.py`, 98,278,505 bytes, 400 trees, 407,928 leaves.

Date: 2026-11-05. Independent of `CQ01Empty`.

## What the forest actually is, measured

| | |
|---|---|
| ensemble output range on a 99%-pinned sweep | **[1.154762, 1.297977]** |
| distinct outputs | **380** |
| spacing between adjacent outputs | min `9.7e-7`, median `1.26e-4` |
| distinct centre-column values in the CA | **3** |
| leaf values across all 400 trees | 33,570 in `[0.007812, 2.989583]` |

That first row is the important one. **The ensemble is nearly constant.** Varying one feature across
its whole useful range moves the output by `0.143` out of a total possible range of `2.98`. And there
are only **380 distinct values** — so as a function it has a tiny image.

## L1 — iterate it: period 1, every time

```
k= 0: onsets [2, 4]  periods [1]  non-repeating 0/7
k= 4: onsets [2, 3]  periods [1]  non-repeating 0/7
k=24: onsets [1, 2]  periods [1]  non-repeating 0/7
k=99: onsets [1, 2]  periods [1]  non-repeating 0/7
```

Every orbit hits a **fixed point within 1–4 steps**. No cycles of length ≥ 2 anywhere, across 5
different coordinates and 7 starting values each. The map is a contraction onto a constant.

## L2/L3 — as a CA: collapses in ≤ 2 steps

```
N= 5 real: onset 1 period 1   distinct centre values 2
N= 7 real: onset 2 period 1   distinct centre values 3
N=11 real: onset 2 period 1   distinct centre values 3

thresholded to binary:
N= 5 binary: onset 1 period 1   density 0.003
N= 7 binary: onset 0 period 2   density 0.003
N=11 binary: onset 0 period 1   density 0.007
```

Three distinct real values total on a ring of 11 sites. The ring **freezes** in two steps.

## L4 — the Rule 30 question, answered trivially

```
length 2000  density 0.0010  distinct real values 3
bit runs: 2  max 1998  mean 1000.00
010 occurrences 0  -- none, so no return gaps
```

**The binary centre column is one bit. Two runs. Length 1998 and 2.** Zero `010` occurrences.

So on this question the forest gives an answer that Rule 30 does not: its centre column *is*
eventually periodic — indeed eventually constant — and it is so overwhelmingly so that the entire
`010` apparatus has no input.

## What this rules out, cleanly

**No thresholding of this forest reproduces Rule 30's structure.** Not the density (0.001 vs 0.50),
not the run distribution (max 1998 vs 15), not the gap law (no `010` at all vs 125,541 at depth 10⁶).
The reason is upstream of any threshold: the ensemble's image has **380 points**, and the CA sees
**3**. A system whose state space is 3 points cannot be dynamically complex.

The failure is not subtle and it is not fixable by choosing better features. It is that a **mean of
400 piecewise-constant trees over a 100-dimensional space, evaluated on a 3-value slice, is constant**.
The information the trees encode lives in the other 97 coordinates, and none of the experiments that
mimic a CA give the forest access to them.

## One genuinely interesting fact

407,928 leaves but only **33,570 distinct leaf values** — a 12:1 ratio. The ensemble is heavily
quantised, because leaf values are averages of few samples (`1.609375 = 103/64`, `0.007812 = 1/128`).
So even in its full 100-dimensional domain, the ensemble output takes at most 33,570 values, and the
mean of 400 of those takes far fewer.

Which means: **for every input, the ensemble's output is a rational with denominator dividing
`400 · 128`.** That is a genuinely finite image on all of `R¹⁰⁰`, and every orbit of any iterate of
it is eventually periodic by pigeonhole alone — `EC-BOUNDED-NOT-FINITE` satisfied properly this time,
because here the image *is* discrete.

That is the exact opposite of Rule 30's position: Rule 30's reconstruction state is discrete and
**unbounded**; this is discrete and **bounded by 33,570**. Same discreteness, opposite verdicts, and
the difference is entirely the bound.

## What "throwing" it taught

1. **The forest cannot be turned into a Rule-30-like object.** Four different constructions, four
   degenerate outcomes.
2. **The degeneracy is measurable in one number** — the 380-point image — so this is not a matter of
   trying harder.
3. **It accidentally instantiates the finite-state case** whose absence makes Rule 30 hard. That is
   useful as a *foil*: the same question, posed on a genuinely finite system, has a provable answer,
   and the proof is pigeonhole.

## Status

- **No change to `CQ01Empty`**, and no claim that it helps.
- `throw_the_forest.py` (v1, buggy) and `throw_the_forest_v2.py` (v2) both retained;
  `v2out.txt` is the run of record.
- The 93.7 MB model is a **copy** in this folder; the original remains at
  `springboard/models/grok_400_trees.py` and is gitignored there. This copy is also gitignored.