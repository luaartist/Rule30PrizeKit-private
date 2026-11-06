# PLAYING WITH THE CLAIM — uncommitted scratch, nothing here is pushed

Three tiers, each stated so it can fail. The fun part is that the third tier is a *different* infinite
obstruction from the one we have been chasing, and the data says it is the more promising one.

## Tier 1 — the measurement claim (safe)

> `p(n) = 3n + O(1)`; the offset `p(n) − 3n` wanders in `[−5, +1]` over `n ≤ 25` and shows no drift out
> of that band.

```
n=1  p=2   p-3n=-1     n=10 p=25  p-3n=-5     n=19 p=54  p-3n=-3
n=5  p=11  p-3n=-4     n=12 p=32  p-3n=-4     n=22 p=64  p-3n=-2
n=8  p=19  p-3n=-5     n=16 p=45  p-3n=-3     n=25 p=76  p-3n=+1
```

So `p(n) = 3n + c` for a *constant* `c` is **false** — the offset oscillates — but "linear complexity
with slope 3" survives. This is the tier I would actually defend, and it is already triple-checked
(Python, Lean, Wolfram).

## Tier 2 — the mechanism claim (interesting, not proved)

> The slope is 3 because exactly three length-`n` factors are right-special, and they have visible form.

Measured `#right-special(n)` = 1, 2, 3, 3, 2, 3, 3, 3, 3, 3, 4, 4 … The actual special factors, written
out:

```
n=6: 000010    000100    100100
n=7: 0000100   0100100   1000010
n=8: 00100100  01000010  10000100
n=9: 000100100 010000100 101000010
```

Every one is a concatenation of the two return words `1001`, `100001` with a partial word at one end.
So the "three special factors" are three *alignment classes* of the return-word tiling, and the slope 3
is the number of partial-word positions that admit both continuations.

**A reduction I tried and it is vacuous:** "right-special ⟺ ends in 0 ∧ the 1-extension occurs". The
prediction over-counts (6 vs 3 at n = 8) because a factor occurring once has only one observed
extension; restated correctly the predicate *is* the definition. So no reduction there — the content is
the count being 3, not a clever predicate.

## Tier 3 — the claim I would actually like to be true (the fun one)

Reframe aperiodicity in terms of **refutation delay** rather than factor complexity:

> For every period `P`, the set `{s : u(s) ≠ u(s+P)}` has **bounded gaps** — every window of length
> `D(P)` contains a mismatch. Equivalently: no period is clean on an infinite tail.

This is exactly aperiodicity (`P` holds eventually ⟺ the mismatch set is finite ⟺ some gap is infinite),
but it is *position-independent*, which factor complexity is not. Measured over 12 000 symbols:

| P | max gap between mismatches | first mismatch |
|---|---:|---:|
| 18 | **255** | 2 |
| 36 | 237 | 0 |
| 54 | 219 | 0 |
| 441 | 207 | 0 |
| 72 | 201 | 0 |

- max over `P ≤ 500`: **255**, at `P = 18`
- median over `P ≤ 500`: **93**
- **multiples of 18 dominate the top of the list** — 36, 54, 72 all inherit the `P = 18` decoy

And the `P = 18` decoy is a *single fixed event*: a 254-long clean stretch covering `s ∈ [1198, 1451]`,
at the same place for every horizon from 2000 to 12000 (it does not grow with depth).

# PLAYING WITH THE CLAIM — addendum: the decoy has a mechanism, and it is a band

Uncommitted scratch. Nothing pushed. This addendum replaces my tier-3 discussion, because three of my
own hypotheses about the decoy died in the space of four probes and what survived is better.

## What the 255 decoy actually is

Not a sparse region — the region `s ∈ [1198, 1451]` has **56 ones in 254 symbols**. It is an exact
18-periodic stretch: 14 full periods of

```
001000010000100001001000010000100001001000010000100001...
```

Under a random model that is a 2⁻²³⁶ event, so it is structure, not luck.

## Islands are common, not exceptional

Census over 12 000 symbols, maximal runs where `u(s) = u(s+P)` for some `P`:

| length | P | starts at | periods |
|---:|---:|---:|---:|
| 254 | **18** | 1198 | 14.1 |
| 236 | 36 | 1198 | 6.6 |
| 218 | 54 | 1198 | 4.0 |
| 164 | 18 | 8218, 3834 | 9.1 |
| 155 | **5** | 2237 | 31.0 |
| 150 | 10 | 2237 | 15.0 |
| 145 | **7** | 1 | 20.7 |

**3416 islands of length ≥ 20.** Primitive periods are 5, 7, 18, 64; the others are multiples
(36 = 2·18, 54 = 3·18, 10 = 2·5, 15 = 3·5), which is automatic — a `P`-periodic island is `kP`-periodic
whenever `kP` fits. So the sequence is **intermittent**: chaotic stretches punctuated by exact laminar
periodic islands, at every depth.

## Two hypotheses of mine that died

1. **"The decoy is a sparse region"** — false, 56 ones in 254.
2. **"The band is autonomous because cell 5 is white"** — false: cell 5 is `1` at 98 of the 254 steps,
   and the longest stretch of cell-5-white anywhere in 4000 symbols is only **4**.

## What survived, and it is sharp

Period in `s` of the projection onto the first `k+1` cells, across the island:

| projection | cells 0..1 | 0..2 | 0..3 | 0..4 | **0..5** |
|---|---|---|---|---|---|
| period | 18 | 18 | 18 | 18 | **none** |

**Critical width 5.** The observable's periodicity lives in the five cells `x(0..4)`; the sixth cell
kills it. Same shape for the period-7 island at `s = 1` (width ≤ 5 periodic, 14 in physical time).

Why width 5 can be periodic while the row is not: `x(4)_{t+1} = x(3) ⊕ (x(4) ∨ x(5))`, so **cell 5 is
absorbed whenever cell 4 = 1** — the OR shield. During the island there are only **14 of 254** steps
where cell 5 = 1 *and* cell 4 = 0, i.e. only 14 moments where the outside can even act, and those
happen to be 18-periodic in effect.

## The reduction this gives

> A width-`k` band is **never** autonomous: `x(k)_{t+1}` needs `x(k+1)`. So the band hierarchy is an
> open chain, and an island is exactly a sojourn in which the single outside cell fails to break the
> band's cycle. Islands are therefore long but finite, and their length is governed by how long the
> shield holds.

That reframes the whole claim in finite terms: at each width there is a **32-state band plus a
2-periodic driver (≤ 64 states)**, and the observed 18-cycle is one of its cycles. The islands are not
"aperiodicity almost failing" — they are a *finite-state phenomenon at every width*, with the open
boundary as the only thing that ends them.

And it explains the measured numbers: `D(P) ≤ 255` for `P ≤ 500` because the longest sojourn found is
254; and the decoy does **not** grow with depth (2000 → 12000), because sojourn length is a property of
the band cycle and the shield, not of depth.

## The refined claim I would now play with

> For each width `k`, the band `x(0..k)` has a finite state space; islands correspond to cycles of that
> space whose single outside neighbour is shielded for a long time. Hence `D(P)` is bounded by the
> longest shielded sojourn, which is a **finite-state** quantity at every `k` — not a limit statement.

If that survives, the obstruction to aperiodicity would have to come from the *unboundedness of the
band width needed*, not from anything infinite inside a fixed band. That is a much more concrete thing
to try to prove or break.

## Postscript: the finite-state reduction is FALSE (my own claim, killed by enumeration)

I claimed above that islands are cycles of a finite band system. Enumerating the closed 5-cell band
(`cell 5 ≡ 0`, driver period 2, 64 states) gives:

```
cycle lengths present: [10]
number of distinct cycles: 1
```

**One cycle, length 10.** The observed island periods are **5, 7, 18, 36, 54, 64** — none of them 10.
So:

> The islands are **not** cycles of the band alone. The band is periodic *while not autonomous*, so the
> period is a **joint** period of the band and its boundary.

The period-10 island (length 150 at `s = 2237`) *is* consistent with the autonomous cycle — so one
family of islands is autonomous and the rest are driven. That is a cleaner picture than my reduction and
it is the opposite conclusion: **the open boundary is not a small perturbation of a finite band, it is
where the period comes from.**

Which means the reduction fails in exactly the way this project keeps finding elsewhere: every width is
open, so no fixed-width finite system contains the phenomenon. The band framing explains *why* the
decoy is long (the shield mutes the boundary most of the time) but not *what* the period is.

## Play status

Five probes, three of my hypotheses dead (sparse region; cell-5-white autonomy; islands = band cycles),
one sharp survivor (critical width 5, shield-muted boundary, 14 unmuted moments in 254), and one clean
negative that is more useful than the hypotheses it killed.

---


1. Enumerate the 5-cell band system exactly (parity × 32 states) and identify which cycles appear as
   islands; check whether the observed periods {5, 7, 18} are exactly its cycle lengths.
2. Check whether the 14 unshielded moments *force* the island to end at 1451, or whether the island
   ends for an unrelated reason.
3. Repeat the island census at 50 000 symbols and look specifically for a **P = 5 island longer than
   254** — the `P = 5` islands already reach 31 periods, so the binding constraint may be the shield,
   not the period.

---

**Status: still nothing committed or pushed** (`HEAD` = `e4c27f7`; this file and the two probe runs are
untracked edits only).


Earlier I claimed decoys were the obstruction — "a gap that does not scale is invisible in the limit".
Here the opposite is measured: the decoy is a **constant 255** while the depth grows to 12000, and it
does not move. If that constancy is real and not an artefact, then a *finite* window refutes every
`P ≤ 500` at *every* depth, and the dead-space objection does not apply to this route.

That reframes the whole thing: the obstruction would have to be **`D(P)` growing in `P`**, not decay in
`s`. So the honest target becomes

> `D(P) < ∞` for every `P`, uniform in `s`.

which is a statement about *return times of mismatches* — a per-period, position-uniform quantity. It is
still infinite (all `P`), but it has a different quantifier shape than "unbounded `p(n)`": one window
per period, at every depth, instead of one prefix per scale.

## What would eat this

1. **A `P` with an unbounded mismatch gap** — i.e. an eventual clean tail. That is exactly eventual
   periodicity, so finding one would *solve* the problem the other way and kill the claim.
2. **`D(P)` blowing up faster than measured** — if at 10^5 symbols some `P ≤ 500` needs a window of
   10^4, the "constant 255" is a small-sample illusion.
3. **`#right-special` dropping to ≤ 2 permanently**, which would flatten the slope.

The measurement I would run next to test (2) — and it is cheap — is `D(P)` at 10^5 and 10^6 symbols for
`P ≤ 500`, watching specifically whether the `P = 18` cluster's 255 holds.

---

**Status: nothing here is committed or pushed.** It is a claim sheet with its own falsifiers attached.
Tier 1 is defended, tier 2 is a mechanism hypothesis, tier 3 is a *proposed* target with one striking
piece of evidence and two obvious ways to die.
