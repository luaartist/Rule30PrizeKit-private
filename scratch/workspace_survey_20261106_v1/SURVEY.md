# Workspace survey — what actually bears on D1 / D2 / D3

Cloned `diophantine-z-q` as asked; surveyed it, `Stacks`, `openai-math`, and — the one that matters —
`Rule30PrizeKit/equivalents`. Verdict up front: the Diophantine breakthrough **does not** change the
calculus for `CQ01Empty`, but the equivalents library **does**, because it already contains the exact
logical shape D1 needs.

## 0. Your correction, verified

The periodic continuation is real and I reproduced it from my own trace. Post-onset word, 225 gaps:

```
counts      {3:38, 5:187}          pairs  33:1   35:37   53:37   55:149
first six   5, 3, 3, 5, 5, 5       sole 33 at 151 -> 154 -> 157 (gap index 1)
gap period  225        binary tail period  sum(gaps) = 1049 = 38*3 + 187*5
```

and the continuation *dominates* the observed factor table, while staying bounded by its own period:

| n | 4 | 8 | 12 | 16 | 20 |
|---|---:|---:|---:|---:|---:|
| observed `p̂` | 7 | 20 | 52 | 101 | **157** |
| continuation `p` | 9 | 26 | 62 | 115 | **175** |
| bound (period 225) | 225 | 225 | 225 | 225 | 225 |

So the continuation has **higher** complexity than the data at every length and is still eventually
periodic. Growth over a finite range and boundedness forever are compatible; D1 is **open**, and the
certificate the data earns is `T_g + P_g ≥ 157` — a lower bound, not a refutation. My "refuted" was
wrong, and the saturation table I built does not repair it: `206` starting positions is not `2^20`
candidate words, so it describes sample occupancy and bounds nothing about the infinite language.

`d1_continuation.py` re-derives all of the above, including the 1049 and the factor comparison.

## 1. `diophantine-z-q` — what it is, and what it isn't

`Z is Diophantine in Q`, Version 2: a fixed quartic in **12,504** variables (12,503 rational witnesses)
with 135,721 nonzero monomials, max coefficient < 2^80, such that `q ∈ Z ⟺ ∃w, P(q,w) = 0`.

Your **292,890,231,905** is the earlier construction, confirmed exactly in `construction/README.md`:
"one free rational input and 292,890,231,904 rational witness variables". So Version 2 is a **23-million
fold compression** of the same statement, from an unmaterialised 23 MB expression spec down to an
explicit quartic.

Caveats it states about itself, which I am keeping attached: the certificate checks prove
projection-preserving equivalence to a pinned source system and the integer expansion, **not** the
source system's arithmetic characterisation of the integers; the Lean formalization is **incomplete** —
48 accepted helper modules, the main bounded-polynomial declaration still contains `sorry`; and AI review
plus finite checks "do not constitute independent human peer review".

**Relevance to `CQ01Empty`: none direct.** Aperiodicity of `u ∅` is `Π⁰₂`
(`∀T,P ∃t ≥ T: u(t+P) ≠ u(t)`), and MRDP/DPRM give Diophantine — hence `Σ⁰₁` — representations of
*r.e.* sets. A `Π⁰₂` fact cannot be extracted from that machinery. What the result *does* demonstrate is
the compression methodology: a gigantic finite object reduced while preserving an exact statement. That
is the same species as the certificate in §0 — 157 distinct factors standing for `T_g+P_g ≥ 157` — one
of which is a 12,504-variable quartic and the other is a 157-entry lower bound.

## 2. `Stacks` and `openai-math` — infrastructure, not mathematics for us

- **`Stacks`**: the Stacks Project formalized in Lean 4 (v4.34.0-rc2) on Mathlib — every tag with
  formalizable content, ~63,000 modules, `StacksFrontier.lean` alone is 5.5 MB, no `sorry`, no
  `native_decide`, axioms limited to `propext`/`Classical.choice`/`Quot.sound`. Algebraic geometry: it
  has **no bearing** on Rule 30. Its only use here is as precedent that large agent-written Lean
  corpora can be kept kernel-clean — relevant to how a `CQ01Empty` proof would eventually be staged
  (human-reviewed core + agent frontier), not to the mathematics.
- **`openai-math`**: 751 preprints in 373 families, ~42% of top-line results formalized, plus reasoning
  traces. The ancestor of the Diophantine work is here: *Hilbert's tenth problem over the rational
  numbers* (October 6, 2026). Nothing in the catalogue is about cellular automata or aperiodicity.

## 3. The find: `Rule30PrizeKit/equivalents` already has the shape D1 needs

This is the asset in the workspace, and neither I nor the door documents have been using it.

- **54 equivalent forms** in `CATALOG.md`, of which **52 are proved** in Lean as **163 theorems named
  `problem1_iff_*`** (plus `problem1_of_*` for the one-way cases), over 103 modules.
- Its README states the point I derived from scratch: Problem 1 is a **`Π⁰₂` sentence**, and
  `DiophantineGraph.lean` already turns it into a polynomial form *without* DPRM — using Matiyasevich's
  exponentiation and Mathlib's `Dioph` closure. So the Diophantine reading of Rule 30 is not new work
  opened by the breakthrough; it is already in our tree.
- Most importantly, the catalogue contains **unboundedness forms**, i.e. exactly the "genuine infinite
  obstruction" you said would be needed:

| form | statement |
|---|---|
| factor growth | **for every N, some prefix has more than N distinct factors of one length** |
| recurrent factors | the words that occur infinitely often number at least `n + 1` for each length `n` |
| LZ | the Lempel–Ziv complexity of the prefixes is unbounded |
| automatic | the automatic complexity of the prefixes tends to ∞ |
| 2-adic | the FCSR (2-adic linear) complexity of `c` is unbounded |
| Hankel | the Hankel matrix `(c(i+j))` has unbounded rank |
| linear span | the shifts `σⁿc` are linearly independent over any field |
| machine | every finite-state predictor errs infinitely often |

Each of these is *proved equivalent to Problem 1* for the centre column. That reframes D1 completely:

> D1 asks us to prove `EventuallyPeriodic (u ∅)`. Its negation is equivalent — for the centre column,
> by proved theorems — to a family of **boundedness failures**. So the productive move is not to gather
> more symbols and watch a deficit widen; it is to prove that one of these properties *fails* for
> `u ∅`. That is an infinite obstruction of a known, named shape rather than a hoped-for one.

The first row is the sharpest and the closest to what we already have. "For every `N`, some prefix has
more than `N` distinct factors of one length" is `∀N ∃prefix ∃n: p̂ > N`. We can verify individual
instances (we have `p̂(20) = 157`, i.e. `N ≤ 157`), and what is missing is precisely the quantifier —
the same sentence we keep writing. The difference is that it now names the target: a pumping argument
that manufactures, for each `N`, a longer prefix with more distinct factors.

There is a structural hook for exactly that, and it is worth stating because it is what makes the
driven half more tractable than the free centre column: since information moves one cell per step,
**index `p` at time `t` depends on the driver only through times `≤ t − p`**. So in the `(p,t)` plane
the dependence on `altCol` is triangular with slope 1. `u ∅ s = drv altCol ∅ (2s+1) 1` is the `p = 1`
diagonal of that triangle, and a pumping argument can exploit the slack: to get a long factor you can
look at deep rows where the driver history is still short.

Checked rather than asserted: flipping the driver at time 5 and comparing two full simulations, no cell
with `t − p < 5` changes, at any `(t,p)` tested — `0` violations. So the triangle is real.



Two caveats, both real: the equivalences are stated for the centre column `c` of the free seed, not for
`u ∅`, so the analogous theorems would have to be proved for the driven-half sequence; and none of the
54 forms is proved *for* Rule 30 — the equivalences are proved, not the statements.

## 4. Corrected door ledger

| door | status after this pass |
|---|---|
| **D1** `EventuallyPeriodic (u ∅)` | **open.** The periodic continuation of the 225-gap word satisfies every observation, so the data cannot refute it. Certificate: `T_g + P_g ≥ 157`. Productive attack: a boundedness failure for `u ∅` (§3), not more data. |
| **D2** `Q01Gap` | open. Module availability and proving the premise are separate tasks — my earlier "needs a file" conflated them. |
| **D3** unbounded driver pattern | open. No completeness theorem makes it the only remaining route; my earlier "the only live door" was wrong for the same reason. |

## 5. What I would do next, in order

1. **Prove the analogue of one unboundedness form for `u ∅`.** Start with "for every `N`, some prefix
   has more than `N` distinct factors of one length", because it needs only factors of a single length
   and the driven-half dynamics are triangular — a pumping argument has somewhere to attach. If it
   lands, D1 is dead *by proof*, not by judgement.
2. **Check whether `u ∅` satisfies any structure that would make D1's premise *true*** — p-recursive,
   automatic, or a Pisot/base-expansion form. `equivalents/Rule30Equivalents` has `problem1_iff_*` for
   each, and the same 103-file pattern would be the template for `u ∅`. This is the branch nobody has
   tried: we have spent the effort trying to refute D1, none trying to satisfy it.
3. **Port `DiophantineGraph.lean`'s method to `u ∅`.** Since `u ∅ s = drv altCol ∅ (2s+1) 1` is a
   computable column too, the same Lucas/binomial/binomial-coefficient argument should give a
   polynomial form for it. That does not prove anything, but it makes `u ∅` an object the `Dioph`
   machinery can see, which is a prerequisite for any definability argument.
4. Only then consider extending the trace. More symbols move `T_g + P_g ≥ 157` upward; they cannot move
   the quantifier.

## 6. Files

- `scratch/d1_status_20261106_v1/d1_continuation.py` — verifies the continuation, the 1049, the factor
  domination, and prints the `≥ 157` certificate.
- This file. `diophantine-z-q` is cloned at `C:\Users\walla\source\repos\diophantine-z-q` (shallow).

