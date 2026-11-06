# Entropy monitors, transfer certificates, and the gap — an inventory

I answered this once by guessing at paths. This is the enumeration first, then the assessment.
Everything below was located by search, and the line numbers are checkable.

## What exists, where

| artifact | path | size | what it computes |
|---|---|---|---|
| `AttractorDetector` | `wolfram-rule30-challenge/src/tph/dynamicflux/attractor_dynamics.py` | 17.7 KB | 729-state (`3^6`) transition matrix, largest-Lyapunov estimate, basin classification by Lyapunov sign |
| four sibling modules | same dir | 9–20 KB | `bidirectional_feedback`, `fstop_control`, `injection_protocol`, `topological_fold` |
| DynaFlux port + results | `scratch/dynaflux_probe_20261105_v1/` | 7 KB + 7 KB | exact-rational port of the C# integrator, periodicity probe, verdicts |
| **Rule 30 transfer certificates** | `scratch/lyapunov_transfer_matrix_certificates.json` | 48 KB | per-slice transfer matrices with `nilpotency_index`, `linear_lyapunov_verified`, `matrix_lyapunov_verified` |
| reservoir "energy theory" | `Downloads/physics/PHYSICAL_RESERVOIR_ENERGY_THEORY_...md` | 10 KB | `ρ(W) < 1` ⟹ fading memory ⟹ Lyapunov stability, citing Jaffe–Witten `Δ = E₁ − E₀ > 0` |
| rigidity / slack horizon | `scratch/slack_horizon_sharpness_20261103_v1/`, `scratch/general_period_proof_20261030_v1/Rule30FiniteBand.lean`, and five more scratch lines | — | `slack_horizon_pair_bound` with constant **25**, `BandAgree`, `BandClosed`, `BandCollision` |
| the paper | `Downloads/physics/arXiv-2611.05189v1/spanning_tree_decompositionsBEST.tex` | 152 KB | *Logarithmic Embeddings into Probabilistic Spanning Trees* — pathwise entropy bound, entropy budget, charging |

## The entropy monitor measures a different object

`attractor_dynamics.py` builds a **729 × 729** transition matrix because its state is a vector of six
trits (`TOTAL_STATES = 729 # 3^6`), then estimates the largest Lyapunov exponent as the mean of
`log` divergence between nearby trajectories, and classifies basins by its sign (`> 0.1` chaotic,
`< -0.1` stable). That is a monitor for a *finite-state trit system*. It is not the center column, it
has nothing to do with `u_empty`, and applying it here would repeat the wrong-object error.

## The Rule 30 transfer certificates are real, and they are a gap

`lyapunov_transfer_matrix_certificates.json` is the Rule-30-relevant artifact: slices `D ∈ [12, 28]`,
each with a state graph, `num_states`, `max_V`, and — the point — a **`nilpotency_index`**, max 10
across the range, with both `linear_lyapunov_verified` and `matrix_lyapunov_verified` true.

A nilpotent transfer matrix has **spectral radius 0**. That is an *infinite* mass gap, the strongest
possible gap, and it is machine-checked per slice. So the machinery the question is asking about exists,
runs, and produces exact certificates. It still proves nothing universal, for one reason:

> the nilpotency index is **bounded and constant in `D`** (≤ 10 while `D` runs 12→28).

That is the same defect the rigidity line already diagnosed. A gap that does not grow with the system is
invisible in the limit.

## The formula `ρ(W) < 1` is a mass gap, with the wrong sign

The reservoir document states the mass-gap formula explicitly, citing Jaffe–Witten for
`Δ = E₁ − E₀ > 0`, and pairs it with `ρ(W) < 1` and Lyapunov stability. That is exactly the mass-gap
analogy, and in that document it is used to *guarantee contraction* — fading memory.

For the growth statement we need the opposite: the object must **not forget**. The three DynaFlux
connectors in `slack_horizon_sharpness_20261103_v1/README.md` already log this as a sign flip:

| connector | verdict |
|---|---|
| EC-DF-1 uniform specialization | instantiating a `∀k` bound at a computed `k` adds nothing, and larger `k` *weakens* the bound |
| **EC-DF-2 sign-inverted accumulator** | DynaFlux contracts `× 0.524` per step; Rule 30's required window **grows** as `1 + n·P` (`windowRadius c = |c| + 1`) |
| EC-DF-3 scalar driver vs spatial neighbour | a scalar driver gives periodicity of *itself*; Jen needs it for an *adjacent column* |

So importing the entropy monitor's contraction imports the wrong sign. That is not a small objection;
it is the whole content of why the A4/reservoir arms measured nothing.

## The mass gap, stated correctly — and it is already in the tree

`DYNAFLUX_RESULTS.md` §6 has the sharper version, and I should have quoted it instead of deriving a
weaker one:

> A mass gap says there is a strictly positive minimum excitation energy. The Rule 30 analogue is the
> rigidity constant: `BandAgree W t u ⟹ W + 25 < u` — agreement cannot persist past a fixed offset.
> That is a gap, and `25` is its size.

and then the failure mode:

```
gap needed to bite:  ~ u − 25,  grows linearly with position
gap actually proved:  constant 25
```

`slack_horizon_pair_bound` (`SlackHorizonSharpness.lean:26`) is the machine-checked form: at horizon
`W(k) = U − 25 − k` with `U = t0 + (K−1)·P`, two distinct survivors satisfy `U − k < u`; at `k = P`,
two survivors would force `u = U`. The sharpness probe then showed the bound is **loose**: across 14
configurations the pool collapses to a single survivor long before `k = P`, with observed `u − j*` of
59–83 against a theoretical 26. So the constant is not merely small — it is not even tight.

Three independent lines agree, then: the nilpotency index (≤ 10), the rigidity constant (25), and the
slack-horizon collapse all produce a **scale-independent** bound, while every route needs one that
grows. That is what "dead space" meant in this project, and it is the honest verdict on the mass-gap
muse: the analogy is real, the gap is real, the gap is the wrong size.

## What the paper's method actually offers — a budget, not a gap

*Logarithmic Embeddings into Probabilistic Spanning Trees* does not use a uniform local gap. Its engine
is a **pathwise entropy bound** with a single global budget:

```
"Its total mass is 3B, and its entropy is at most 3B log n.
 This single entropy budget will pay for all charged edges throughout."        (lines 550-551)
```

plus an entropy telescoping over a refinement, binary entropy of splits, and a charging scheme where
every capture is paid for out of the budget rather than out of a local margin.

**That is exactly the shape our three failures cannot supply.** Every local route here dies because the
demand at scale `u` is `~u` while the supply is a constant. A charging argument reverses it: charge each
demanded distinguishable object to a *total* budget that grows with the prefix, then pigeonhole. It is
the one method in the inventory whose bound scales by construction.

## The proposal, with what would falsify it

Restate the growth statement as a charging problem:

> For each `N`, exhibit `N` positions whose length-`n` factors are pairwise distinct. Charge position
> `i` its factor; suppose only `K` distinct factors exist and charge each *factor* once, from its first
> occurrence. Derive `N ≤ K` from a budget bound, and contradict `K < N`.

That needs three inputs, in increasing difficulty:

1. **a supply function** — a bound on how many first-occurrences can fall in a window (this is what the
   paper's `3B log n` plays the role of);
2. **a locality/expansion lemma** — the rigid-band material (`bandAgree_step`, `band_future_agree`) is
   the natural candidate, since it already bounds how far agreement propagates;
3. **the scale-independence removed** — the step that is missing everywhere: the bound must be a
   function of `n`, not a constant.

**Falsifier I would run first:** compute, for each `n`, the number of *first occurrences* of length-`n`
factors per unit window as `n` grows (12k symbols is cheap). If that rate decays faster than `1/n`, the
budget route is dead in this form and the renormalisation route from `DYNAMICS_AND_METHOD.md` is the only
one left. If it decays like `1/n` or slower, the budget route is live.

## Correction to what I wrote earlier

`DYNAMICS_AND_METHOD.md` §(a) said nothing transfers from the mass-gap direction. **Too strong.** Three
connector verdicts (EC-DF-1/2/3), a machine-checked rigidity constant with its sharpness measured, and a
48 KB set of nilpotent transfer certificates already exist in this tree and are directly on point. What
does *not* transfer is the **spectral form** of the gap (contraction, `ρ < 1`, entropy monitor) — that has
the wrong sign. The useful transfer is the **budget/charging form**, which is in the paper.

## Not claimed

No proof of the growth statement, none of `CQ01Empty`, `Q01`, `3A`, `Problem1`. The rigidity constant 25
is not improved here; the 30-unit improvement (`25 → 55`) named in `DYNAFLUX_RESULTS.md` is still the
stated requirement, and `rigidity_shortfall_of_demand` still shows `P` and `K` cannot supply it.

