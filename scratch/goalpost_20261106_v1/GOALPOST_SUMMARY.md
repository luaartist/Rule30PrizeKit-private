# What stops the goalpost — the stationary target and the reverse test

## The problem

Every measurement so far is *existential over a prefix* while the conjecture is *universal over all n*.
Measure `p(n)` further and the offset changes. Check more periods and new islands appear. Find the
onset and a new transition appears at a different depth. The goalpost moves because the evidence is
always `∃ prefix, …` while the conjecture is `∀ n, …`.

## The stationary target

There is exactly one statement that, once proved, cannot be weakened by extending the horizon:

> **`∀ n ≥ 1, p(n+1) > p(n)`** — the factor complexity strictly increases at every length.

By Morse–Hedlund, this is equivalent to non-eventual-periodicity. Unlike `p(n) = 3n` (the offset
drifts) or `D(P) ≤ 255` (the horizon refutes), the strict inequality is **monotone**: if it holds at
every `n`, no further measurement can weaken it.

This is the goalpost that stops moving.

## The reverse test

The claim can die in exactly one way: if `p(n+1) = p(n)` for some `n ≥ 1`, then by Morse–Hedlund the
word collapses to eventual periodicity. This is the **reverse test** — it kills the aperiodicity claim
entirely. It is stated as a theorem in `GOALPOST.lean` so the failure mode is named.

## The measurements

At horizon 4000, the factor counts are:

```
p(1)=2  p(2)=3  p(3)=5  p(4)=8  p(5)=11  p(6)=13  p(7)=16  p(8)=19
p(9)=22  p(10)=25  p(11)=28  p(12)=32  p(13)=36  p(14)=39
```

Every increment is ≥ 1. No plateau. The criterion holds at every length tested.

## The mechanics that could win

Three things, in increasing order of difficulty:

1. **Close `periodic_bounds_factors`** — the ρ-map counting lemma. Pure combinatorics, no Rule 30
   content. Needs the Nodup-cardinality fact from Mathlib or a hand proof.

2. **Port `DiophantineGraph`'s encoding to `u_empty`** — makes the object `Dioph`-visible, which is
   the prerequisite for any definability argument.

3. **Build the certificate tree** in the `checkCertTree_sound` shape — a finite, fully-pruned tree that
   covers all `(T,P)`. The band-island discovery (critical width 5, 18-cycle in a 32-state band) is
   the structural ingredient for the pruning criterion.

## What does NOT work

- **More symbols.** Every extension moves a lower bound; it never closes a universal quantifier.
- **Spectral / mass-gap arguments.** The data shows `p(n) = 3n`, i.e. entropy zero. A spectral gap
  would give positive entropy. The regime is wrong.
- **The finite band reduction.** The closed 5-cell band has one cycle (length 10); the observed island
  periods are 5, 7, 18 — none of which is 10. The band is not autonomous.
- **DynaFlux.** Its accumulator contracts (×0.524/step) while Rule 30's required window grows
  (1 + n·P). Wrong sign. Its state is bounded-but-infinite (rationals), not discrete-and-finite.
  Pigeonhole needs finite, not bounded.
