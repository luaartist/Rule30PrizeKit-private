# Research specification — state this before the next probe

Written after the retraction in `CERTIFICATE.md` §7. Purpose: fix which implication any next probe
investigates, and in which hypothesis class, so a null result cannot later be read as a barrier.

## 1. What is settled

| statement | status |
|---|---|
| `∃ x, ∀ K, ¬ Occurs010 (boundaryOfFree x) K` | **compiled** — `rigidity_only_avoiding_boundary` |
| `¬ ∀ x, ∀ W, ∃ K ≥ W, Occurs010 (boundaryOfFree x) K` | **compiled** — `not_universal_rigidity_recurrence` |
| survivor's first three free bits force `Occurs010` at `K = 3` | **compiled** — `survivor_prefix_forces_occurs` |
| survivor is not everywhere-avoiding | **compiled** — `survivor_prefix_not_everywhere_avoiding` |
| survivor has occurrences beyond every cutoff | **open** |

The first two and the last two are complementary, not in tension. The constructive witness is a
counterexample to *universal skeleton-only* recurrence; the finite-prefix theorem explains why that
witness cannot be retuned to match arbitrary initial data. Nothing here reopens the construction.

## 2. The two targets, kept separate

Let `d(t) = zrow (Ψ empty) (t, 1)` — the actual driver.

**Target A — mechanism-specific recurrence.**
```
∀ W, ∃ K, W ≤ K ∧ Occurs010 d K
```
Reduction already compiled: `cq01Empty_of_unbounded_driver`.

**Target B — support.**
```
no finitely supported constrained left row has complemented free bits eventually 3-or-5 gapped
```
Upstream form: `Rule30GateTrap.Q01Gap`, with `CQ01Empty_of_Q01Gap` proved and `Q01Gap` **open**.

Each suffices for `CQ01Empty` independently. **Neither cross-implication has been established in this
work.** Note that this is *not* a claim of logical independence: Target A is about one actual driver,
while `Q01Gap` is quantified over all finitely supported constrained left rows, so their statements
have different scope and no non-implication has been proved either.

## 3. Why they must not be conflated

> An avoiding reconstruction can still have infinitely many black cells.

So a proof that the gap law is insufficient to force `010` recurrence would **not** show the gap law is
insufficient to force infinite support. `¬Occurs010` and finite support are different properties of the
reconstruction; the former is about a length-3 window at every depth, the latter about the tail of the
cell row. A demonstration for one says nothing automatic about the other.

Corollary that matters for reading any future probe: **refuting sufficiency of the gap language for
Target A leaves Target B untouched**, and leaves the actual sequence untouched in both cases.

## 4. Hypothesis ladder — state the class with every result

Every theorem and probe must name its class, because enlarging the class strengthens the theorem and
may admit counterexamples absent from the actual sequence.

| class | hypotheses | counterexamples possible that the actual sequence excludes |
|---|---|---|
| **G1 gap language** | **`v = u_empty`** (NOT `¬v`) eventually 3-or-5 gapped, **plus nonvacuity** — see below | yes — many sequences are gapped |
| **G2 trap-path** | the trajectory passes through the specified trap states (`u_empty_146`, `u_empty_black_within`, `entry_empty`, …) | fewer |
| **G3 actual trajectory** | everything known about `u_empty` specifically | none |

**Sign, corrected.** The gap law constrains black-cell gaps in `v = u_empty`. The free-bit sequence is
its complement: `x = ¬v`. The reconstructed boundary is therefore

    d = boundaryOfFree (¬v)

For the constructed witness the conversion is `v_avoid = ¬ limitFree seed`. **The gaps must be measured
in `v_avoid`, not in `limitFree`.** The complement is not gap-preserving: `100100…` has black gaps `3`,
while its complement `011011…` has black gaps alternating `1` and `2`. An earlier version of this table
wrote `¬u_empty`, which was a sign error.

**Nonvacuity, decided: G1 requires it.** `GapOK` alone is vacuous on an all-white tail — an eventually
all-zero `v` satisfies it trivially, and `¬v` then eventually all-one would make any "G1 does not force
Target A" counterexample vacuous. So G1 is

    G1  =  GapOK  ∧  (unboundedly many black cells)

The second conjunct is the actual driver's stronger black-within-window property
(`u_empty_black_within`), not a convenience: it is what excludes the trivial tail.

`limitFree`'s witness lives in the bare skeleton class, **below** G1 — it satisfies `d(even) = true` and
nothing else. That is precisely why it is a legitimate counterexample to skeleton-only recurrence and
irrelevant to G1–G3.

## 5. The next probe, and what it can and cannot decide

**Implication investigated:** does class G1 (gap law **plus nonvacuity**, on `v`) alone suffice to force
Target A?

**Probe question, stated exactly:**

> For variable `v`, do the explicitly chosen eventual gap and nonvacuity hypotheses imply
> unbounded depthwise `010` in `recon (boundaryOfFree (¬v)) (·, 1)`?

**Probe:** test `v_avoid = ¬ limitFree seed` against **exactly those hypotheses** — gaps measured in
`v_avoid`, not in `limitFree`, and nonvacuity checked too.

**Finite probe outcomes are not certified outcomes.** These are different rows:

| outcome | what it establishes |
|---|---|
| no violation in the tested prefix | **finite compatibility only** |
| a violation at `s ≥ 146` | this witness fails the law starting at the fixed cutoff `146` |
| violations at finitely many tested indices | does **not** exclude a later eventual regime |
| **a proof** that this avoiding witness satisfies the full G1 hypothesis | refutes G1 sufficiency for Target A |
| **a proof** of violations arbitrarily far out | refutes eventual satisfaction for this witness |

The word **certified** matters. The compiled avoidance theorem supplies one half of the counterexample
(avoidance at every `K`, proved). The infinite gap-law half still needs proof — a finite scan cannot
certify an eventual law. Until that half is proved, no row below the third is available.

And even a fully certified counterexample closes only **the proposed universal G1-to-recurrence
implication**. It does not close every possible use of gap information together with actual-trajectory
constraints. A violation scan is the null outcome and must not be written up as a barrier.

**Not a probe of:** whether `u_empty` recurs (that is the target itself), nor infinite support (Target B),
nor anything at class G2 or G3.

## 6. Routes, kept distinct

For Target A: (a) the gap language alone forces it; (b) the trap trajectory or driven evolution forces
it. For Target B: the upstream `Q01Gap` route, which needs no recurrence of this particular word.

Given the §5 asymmetry, the cheapest high-value probe is the one above; but its ceiling is a
**negative** result about route (a), not progress on Target A itself. If it returns the null outcome,
the honest next step is to state which G2 hypothesis to add — not to re-run the same class.

## 7. What would change this plan

- A **certified** G1 counterexample — this avoiding witness proved to satisfy `GapOK ∧ nonvacuity` —
  kills route (a) and redirects to G2. Not a finite scan; see §5.
- **The relevant converse is eventual avoidance, not everywhere avoidance.** `¬(unbounded occurrence)`
  is
  ```
  ∃ W, ∀ K ≥ W, ¬ Occurs010 (d, K)          (eventual avoidance)
  ```
  Finite support already gives an eventually white time-1 row, hence eventual avoidance — that direction
  is easy. The converse worth investigating is

      eventual avoidance  ⟹  FinSupp (lam d)

  **within an explicitly stated class.** If proved there, it connects infinite support with unbounded
  occurrence in that class. An everywhere-only converse is weaker and does not accomplish this: the
  everywhere statement is about a strictly smaller set of sequences, so it says nothing about the
  eventual complement.
- Obtaining `Rule30GateTrap` in the build: makes class G2 statable without a named hypothesis.

## 9. Finite diagnostic — RESULT (null outcome, pre-declared)

`gap_diagnostic.py`. Transcribes `step` / `stages` / `limitFree` exactly as committed, then tests
`v_avoid = ¬ limitFree seed` against the gap law at indices `≥ 146`.

**Self-check, stated at its true strength.** The reconstruction of `limitFree` contains **0** occurrences
of `010` over the whole tested range for both seeds, matching the compiled `limitFree_avoids`.

This is a **regression check on one property — not a validation that the transcription is the function
`limitFree`.** Many avoiding sequences share that property, so passing it cannot identify the function.
Identity rests on two other things: the transcription follows the committed definitions term by term, and
the coordinates below were reproduced independently by an external Wolfram computation. The property
check would catch a transcription that failed to avoid — it would not catch one that avoided differently.

| initial free bit | adjacent blacks | first gap violation |
|---|---|---|
| `x(0) = 0` | `v(148) = v(149) = 1` | black at `148`, next-black gap `1` |
| `x(0) = 1` | `v(149) = v(150) = 1` | black at `149`, next-black gap `1` |

Counts over the tested range (`≥ 146`, 200 free bits): **19** gap violations for seed 0, **20** for seed 1.
Not an isolated index.

Either allowed next-black gap (3 or 5) requires the following bit to be white, so an adjacent black pair
is a violation of `GapOK` from the fixed cutoff `146`.

**This is the pre-declared null outcome.** Per §5, it establishes exactly one row:

> the canonical avoiding witnesses with `x(0) = 0` and `x(0) = 1` have **repeated violations in the
> tested post-`146` interval** of the black-gap law.

Phrasing safeguard: they are **not** shown to "leave G1 and stay out". The violations are observed in the
tested interval; persistence beyond it is not established, and later eventual satisfaction stays
unresolved. What is excluded is `GapOK` on the tested range, nothing more.

It does **not** establish: that a gap law could not hold after a later cutoff; that no other avoiding
boundary satisfies G1; that G1 is sufficient for Target A; anything about Target B or `CQ01Empty`.

**No further violation hunt.** Accumulating more failures along the same construction tests nothing new.

### What it does establish

The simplest avoiding construction does not automatically survive the first additional actual-driver
constraint. So the two questions separate cleanly:

1. Can the avoiding construction be modified while preserving the gap-language restrictions?
2. Can those restrictions be proved incompatible with eventual avoidance?

Neither is answered. The skeleton-only counterexample remains valid and is untouched.

### Provenance

Coordinates computed by a Python transcription; independently reported by external Wolfram computation
of the same construction, agreeing on `(148,149)` and `(149,150)`. **Not** a Lean theorem about
`limitFree` — a Lean proof of the coordinates would need a `decide`-style evaluation of ~150 stages,
which is not attempted here.

## 10. Accounting, corrected

- Skeleton-only recurrence refuted: **compiled**.
- Survivor forces `K = 3`: **compiled**.
- Canonical witnesses fail `GapOK` at `146`: **computed, cross-checked, not Lean-proved**.
- Eventual avoidance for the actual driver: **open**.
- Eventual avoidance ⟹ finite support in a stated class: **open**.
- No cross-implication between Targets A and B established.

## 11. Next phase — constrained extension (class specified before implementing)

**The question is reframed, not continued.** The diagnostic above ran the canonical selector and checked
its failures *afterwards*. The next question is whether extensions can be chosen with the gap restriction
participating from the start:

> gap-compatible prefix + reconstruction avoidance  ⟹  which extensions remain possible?

### Class specification — chosen: (b) arbitrary eventual cutoff plus nonvacuity

| option | status |
|---|---|
| (a) fixed post-146 law and entry bit | **subsumed by (b)** as the case `W = 146`; not pursued separately |
| **(b) arbitrary eventual cutoff + nonvacuity** | **chosen** |
| (c) stronger trap-path constraints | **out of reach** — needs `Rule30GateTrap` in the build, currently absent |

Why (b): it is the most permissive gap-only class, so a counterexample there refutes route (a) for *every*
cutoff at once rather than for `146` alone. Class (c) cannot even be stated without the upstream module.

Formally, class (b) is

    ∃ W, GapOKfrom W v   ∧   unboundedly many black cells in v
    with   d = boundaryOfFree (¬v)

### The enabling observation, and its caveat

If `v` is **eventually periodic**, then `x = ¬v` and hence `boundaryOfFree x` are eventually periodic in
the boundary index, so `recon (boundaryOfFree x) k 1` should be **eventually periodic in `k`**. Then
"avoids `010` at every depth" is *decidable*: for eventually periodic reconstruction, `010` either never
occurs or occurs infinitely often, and one period plus a bounded transient decides which.

**Caveat, stated before use:** I have *not* verified that the reconstruction of an eventually periodic
boundary is eventually periodic. It is plausible from translation invariance of the recursion
(`recon a (k+2) t` reads only lower depths at shifted times) but it is an assumption, not a lemma. It must
be checked, or the search must verify periodicity empirically on the computed range rather than assume it.

### Concrete search space

Within the eventually-periodic subclass, the gap condition is purely combinatorial: a cyclic arrangement of
gaps `g_1 … g_m ∈ {3,5}` with period `p = Σ g_i`, blacks at the cumulative sums. So the search is

- enumerate cyclic gap words over `{3,5}` for total period `p ≤ P`;
- build `v`, then `d = boundaryOfFree (¬v)`;
- test avoidance over several periods of the reconstruction.

This is finite and cheap, and it reaches exactly the part of class (b) where the infinite implication
becomes decidable.

### Interpretation rules, fixed in advance

| outcome | establishes |
|---|---|
| a hit: gap-satisfying `v` whose reconstruction avoids `010` | a counterexample to route (a) **in the eventually-periodic subclass** of (b) — and, if the periodicity lemma is verified, in (b) itself |
| no hit for `p ≤ P` | **evidence only** — says nothing about `p > P`, and nothing about non-periodic members of (b) |
| any result at all | says **nothing** about class (c), nothing about `u_empty`, nothing about `CQ01Empty` |

Even a complete search of the eventually-periodic subclass would **not** decide class (b), which contains
non-periodic sequences. Exhaustion of a subclass is not exhaustion of the class — this is the same
bounded-versus-infinite distinction that §5 and §9 exist to enforce.

### Prerequisite 1 — DISCHARGED (compiled)

`FrontierSelectability.lean`, axioms `[propext, Quot.sound]`, no `sorryAx`:

```lean
theorem recon_tail_periodic (a : Nat → Bool) (T P : Nat)
    (hper : ∀ t, T ≤ t → a (t + P) = a t) :
    ∀ k t, T ≤ t → recon a k (t + P) = recon a k t

theorem boundaryOfFree_eventually (v : Nat → Bool) (S p : Nat) (hp : 0 < p)
    (hv : ∀ s, S ≤ s → v (s + p) = v s) :
    ∀ t, 2 * S ≤ t → boundaryOfFree (fun i => !v i) (t + 2 * p) = boundaryOfFree (fun i => !v i) t
```

The first is the enabling lemma: **the temporal cutoff `T` and period `P` are common to all depths**, so
`R_k` is determined by its `T+P` values at `0 … T+P-1` and the depth state `(R_k, R_{k+1})` lives in a
finite set. The second supplies the boundary parameters for the class: `v` eventually periodic from `S`
with period `p` gives boundary cutoff `2S` and period `2p`.

**Withdrawn (was: "so the assumption flagged in §11 is no longer an assumption").** That overstated it.
What `recon_tail_periodic` establishes is strictly conditional:

> **IF** the boundary has tail period `(T, P)`, **THEN** every depth has the same `(T, P)`.

It does **not** establish: that `(R_k, R_{k+1})` is finite for the genuine driver (no such `(T,P)` is
known for `d`); nor depth periodicity by pigeonhole (that argument is not formalized); nor anything about
`zrow (Ψ empty)`. Source-verified: the file contains no `stepState`, `sigma`, encoding, decoding, or
`F(S_k) = S_{k+1}` declaration. So "not implemented" is source-verified.

What survives is the enabling step: *given* `(T,P)`, `R_k` is determined by its `T+P` values on
`0 … T-1, T … T+P-1`, so the depth state is a finite object. The pigeonhole step and the driver bridge
remain open.

**Implementation guard.** `recon_tail_periodic` permits `P = 0` (the equality is then vacuous), and a zero
period imposes no restriction on an infinite tail and cannot justify the encoding. The encoding theorem
must therefore carry its **own** `P > 0` premise rather than inherit positivity from that lemma.

**Next mathematical object** — not another witness: the exact type of `stepState S_k = S_{k+1}`, with the
transient `0 … T-1` retained, `P > 0` carried explicitly, and the wrap `T+P → T` (never `→ 0`).

The successor map, the state, and the transition for the record:

```
σ i        = i+1 if i+1 < N else T                       N = T+P
S_k        = (u, v) with u i = R_k i, v i = R_{k+1} i,  0 ≤ i < N
F (u, v)   = (v, w) with w i = v (σ i) ⊕ (v i ∨ u i)
target     = F (S_k) = S_{k+1}
```


Still **not** formalized: the pigeonhole step itself (finite state ⟹ eventual repetition in depth), and
the exact-update correspondence for the state transition.

## 12. Three logical corrections to §11

**Occurrence is three-way, not two-way.** §11 said an eventually periodic sequence "either never contains
`010` or contains it infinitely often". Correct:

> it may contain **no** occurrences, **finitely many transient** occurrences, or **infinitely many
> recurring** occurrences.

After extracting the exact state transient and cycle: `010` in the repeating output cycle (including
wraparound windows) means unbounded occurrence; no `010` in that cycle means **eventual avoidance**, even
if the transient contains occurrences. Everywhere-avoidance additionally needs the transient and its
boundary with the cycle.

**Eventual avoidance suffices for the Target-A refutation.** Requiring everywhere-avoidance would
needlessly exclude valid candidates. The counterexample to route (a) needs
`∃ W, ∀ K ≥ W, ¬ Occurs010`, not `∀ K, ¬ Occurs010`.

**Class inclusion cuts one way only.** `(a) ⊂ (b)`, so: a theorem over all of (b) covers (a); a
counterexample in (b) refutes the universal claim over (b); but it refutes the **fixed-`146`** claim only
if that witness also satisfies the fixed-`146` hypotheses. The broader class gives more room to *find* a
counterexample; it does not make each counterexample apply to every narrower class. §11's phrasing
"refutes route (a) for every cutoff at once" was too strong in this respect and is corrected here.

**Enumeration scope.** The cyclic gap-word search covers **purely** periodic candidates. Eventually
periodic candidates may carry a finite prefix; the prefix-plus-period representation above handles them,
but the enumeration must include prefixes explicitly if it claims to cover them.

**Resource caps return "undecided".** The finite-state theorem guarantees eventual repetition in depth;
it guarantees nothing about a particular search budget reaching it. A cap is not a negative result.


`CQ01Empty` is a milestone, not the center-column problem. The million-bit dataset is a finite resource;
its existence supports experiments, not infinite theorems. No statement here should be phrased as
excluding a proof architecture — `finite entry + invariant closure` remains live and is the upstream
shape.
