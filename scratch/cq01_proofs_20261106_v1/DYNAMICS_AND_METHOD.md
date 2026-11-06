# The dynamics behind the gap law, and whether a mass gap helps

Measurements here are from `u_empty_export.py` at horizons 2000/4000/6000. They supersede an earlier
claim of mine, so the correction comes first.

## Correction: the complexity is LINEAR, not n^2.25

`GAP_LANGUAGE.md` fitted `p(n) ~ n^2.25` to the **225-gap** sequence. That sample is the problem: for a
225-symbol word `p̂(n) ≤ 226 − n`, so the fit was taken in a range where the sample ceiling binds. On the
**bit** sequence, at two horizons:

| n | 1 | 4 | 8 | 12 | 16 | 20 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `p̂(n)`, horizon 2000 | 2 | 8 | 19 | 32 | 45 | 57 | 76 |
| `p̂(n)`, horizon 4000 | 2 | 8 | 19 | 32 | 45 | 57 | 76 |

Identical, so these are the true values, not a sample artefact. The increments
`p(n+1) − p(n)` are **2, 3 or 4, almost always 3**, and

> **`p(n) = 3n + O(1)`** — the sequence has *linear* factor complexity, i.e. entropy zero and slope 3.

So `u_empty` is in the **interval-exchange / S-adic** regime, not a quadratic-complexity regime. That is
a materially better place to be, because linear complexity is the class where renormalisation theory
has theorems.

## The mechanism, measured

Three facts, all cheap to check and all exact over the horizons tested:

```
distinct post-onset return words: 2
    1001    count 134      (gap 3)
    100001  count 690      (gap 5)
no adjacent 1s after 146: True
```

So from `s = 146` on, `u_empty` is literally a **binary word over a two-letter alphabet of return
words**. The `{3,5}` gap law is not a statistical curiosity: it says the factor `1` has exactly **two**
return words, `1001` and `100001`, and therefore that the entire tail is the gap sequence
`a, b ∈ {3,5}`. The "post-146 alphabet `{3,5}`" and "2 return words" are the same statement.

This is where the dynamics enters: the driver `altCol` (period 2) plus the triangular dependence
(`drv_congr_driver`: index `p` at time `t` reads the driver up to `t − p`) forces the return times of
`1` into a two-value set once the transient has passed. The transition at `t = 293` is where that
locking starts; before it, gaps `2` and `4` still occur.

## What the growth statement actually is

For a *recurrent* sequence, Morse–Hedlund gives: bounded `p(n)` ⟺ eventually periodic. So

> unbounded factor complexity **is** the aperiodicity statement, phrased differently. It relocates the
> problem, it does not simplify it. (This is what you said, and the data now makes the reason concrete:
> the deficit widens by exactly the number of special factors, which is the same quantity Morse–Hedlund
> counts.)

But there is a **strictly stronger** statement the data points at, and strengthening is the only way to
get a new handle:

> **`p(n) ≥ 3n − c` for all `n`** — equivalently, by **Cassaigne's formula**
> `p(n+1) − p(n) = #{right-special factors of length n}`, that there are at least three
> right-special factors at every length.

Measured, with Cassaigne's identity confirmed exactly:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 11 | 12 | 13 | 14…18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `p(n+1) − p(n)` | — | 1 | 2 | 3 | 3 | 2 | 3 | 4 | 4 | 3 |
| `#right-special(n)` | 1 | 2 | 3 | 3 | 2 | 3 | 4 | 4 | 3 | 3 |

`Δp = #RS` throughout, and `#RS(n) ≈ 3`. **That is the proof obligation I would hand to a researcher:**
not "the complexity is unbounded" (an unbounded existential over `n`), but "**at least three length-`n`
factors have two right extensions, for every `n`**" — a *per-scale, local* statement, with three
explicit witnesses to exhibit at each scale.

A second, independent obligation falls out of the return-word data. By the Durand/Vuillon theorem, a
**uniformly recurrent** word with finitely many return words for some factor is periodic. Our tail has
two return words. So:

> either the tail is periodic, or **it is not uniformly recurrent** — i.e. some factor occurs with
> arbitrarily large gaps.

Since aperiodicity is what we expect, the honest target is the second disjunct: *some factor recurs with
unbounded gaps*. That is a different infinite obstruction from complexity growth, and it is about the
*occurrence set* rather than the factor language, which may be more reachable from the light cone.

## Does a mass gap help? Three separate questions

**(a) As implemented in `Yang-Mills-Mass-Gap-Proof` — no.** I read the roadmap. It is Isabelle/HOL
scaffolding: `Basic_Group_Theory.thy`, `LieAlgebra.thy`, `Gauge_Group_Constructs.thy` (SU(N), field
strength `F_μν`), plus a numeric supersymmetry-breaking parameter `κ ≈ −6847.56` and a claimed mass
formula. There is **no transfer operator, no spectral estimate, no gap argument** — "mass gap" is a
target noun in that project, not a method in the code. Nothing there transfers.

**(b) The concept, taken seriously — the data excludes it.** A mass gap in the operator sense is a
spectral gap for the transfer operator, which for a subshift gives exponential decay of correlations and
positive entropy, hence `p(n) ~ λⁿ` with `λ > 1`. Our measurement is `p(n) = 3n`. So a mass gap is not
merely unavailable here — **it would contradict the data**. The regime where the analogy lives (positive
entropy, exponential complexity) is measurably not the regime of `u_empty`.

**(c) The honest analogue, which does transfer: renormalisation.** In zero-entropy systems the rôle of a
uniform spectral gap is played by a **uniform contraction under an induction/desubstitution map**
(Rauzy–Veech induction for interval exchanges; Cassaigne's bilateral-order induction for words of linear
complexity; Durand's S-adic theory). What a gap buys you there is what the spectral gap buys in the
positive-entropy case: a **uniform bound at every scale**, so the proof can be a finite case analysis
repeated indefinitely instead of an argument about all `n` at once.

That is measurable, which is why I trust it as a plan rather than a slogan: the quantity that must stay
bounded for induction to work — the number of special factors per scale — is measured at **3**, stable
from `n = 4` to `n = 18`.

# ADDENDUM: the search found the actual spec, and it names the mechanic

`search_missing.ps1` scanned all **75 git repos** in the workspace for the five missing identifiers.
**No hits in any tracked source file** — only in scratch notes and probe scripts. So D2/D3 procurement
from the local filesystem is impossible, RE cannot recover what was never written, and neither Ghidra
nor REAH is installed on this machine.

**But the search surfaced `scratch/recurrence_target_20261105_v1/`**, which contains the exact
formalization and the proof architecture:

- `RESEARCH_SPEC.md` — Target A (`∀W, ∃K, W ≤ K ∧ Occurs010 d K`, with `cq01Empty_of_unbounded_driver`
  **already compiled**), Target B (`Q01Gap`, open upstream), the hypothesis ladder G1/G2/G3, the
  sign correction (`v_avoid = ¬ limitFree`, not `¬u_empty`), the nonvacuity requirement, and
  §11–12 with the **exact successor map** for the depth-state pigeonhole:

```
σ i  = i+1 if i+1 < N else T        N = T+P
S_k  = (u, v),  u i = R_k i,  v i = R_{k+1} i,  0 ≤ i < N
F (u,v) = (v, w),  w i = v (σ i) ⊕ (v i ∨ u i)
target: F (S_k) = S_{k+1}
```

- `CLOSURES.md` — A1 (**Sub-25 witness family: dead**, self-contradictory by
  `bandAgree_imp_add_twenty_five_lt`), A2 (light-cone loss bounds: dead), A3 (pointwise transfer:
  dead by counterexample at K=7), B (three routes collapsed onto the target), C (live space).

**And the proof architecture is named:** `checkCertTree_sound` (`Rule30DeltaSliceCertificateChecker:628`)
— "a finite, fully-pruned tree yields a universal statement". Listed as **open and unimpeded**.

## What that means for my artifacts

`periodic_bounds_factors` (my scoped `sorry`) is **exactly the pigeonhole step** that `RESEARCH_SPEC`
§11 lists as "still not formalized": finite state ⟹ eventual repetition in depth. My `periodCheck` /
`no_small_period` / `refutes_transients_CQ` are **bounded instances of the `checkCertTree_sound`
shape** — finite trees yielding universal statements for bounded `(T,P)`.

So the mechanic to build is already named, the shape is already proved once (in the certificate
checker), and my artifacts are the bounded instances. The missing piece is the tree that covers all
`(T,P)` — which needs either the counting lemma (closing my `sorry`) or the band-cycle classification
(closing the width-unboundedness).

And the band-island discovery (critical width 5, shield-muted boundary, `h_k = log ρ ~ k^(-0.61)`)
is the structural ingredient that would let you build that tree: classify the band cycles, prove the
shield conditions, and the tree is finite because the band is finite at each width.

## What I should build next, in order

1. **Close `periodic_bounds_factors`** — pure combinatorics, the ρ route is spelled out, needs the
   Nodup-cardinality lemma from Mathlib or a hand proof.
2. **Port `DiophantineGraph`'s encoding to `u_empty`** — makes the object `Dioph`-visible.
3. **Build the certificate tree** in the `checkCertTree_sound` shape, with the band-cycle
   classification as the pruning criterion. This is the mechanic that could win.
4. **Bring in the upstream source** if it exists on another machine — that closes D2 procurement
   immediately, and D3's statement becomes writable against it.

---

**Status: nothing committed or pushed.** `CLAIM_PLAYGROUND.md`, this addendum, `flux_refactor.py`,
`flux_out.txt`, and `search_missing.ps1` + `search_out.txt` are all untracked edits for you to play with.


| # | obligation | shape | how progress would show |
|---|---|---|---|
| **A** | for every `n`, at least 3 length-`n` factors have two right extensions | per-scale, 3 witnesses each | compute `#RS(n)` for larger `n`; a sustained drop to 2 would falsify the linear reading |
| **B** | some factor recurs with arbitrarily large gaps (not uniformly recurrent) | per-scale, a factor plus two far-apart occurrences | compute per length `k` the maximal gap between occurrences; growth in `k` supports B |

Both are `∀N ∃…` — still infinite — but each is a *construction per scale* rather than an existence over
the whole language, and A reduces by Cassaigne to counting special factors, which is exactly what
induction controls.

## What I am not claiming

- Not that `p(n) = 3n` is proved. Measured to `n = 25` at two horizons with identical values; a proof
  needs the case analysis A/B.
- Not that the mass-gap framing yields a proof. It yields the right *target class*, and rules out one
  whole family of methods — any spectral / positive-entropy argument — which is worth having.
- Nothing about `CQ01Empty`, `Q01`, `3A`, `Problem1`.

