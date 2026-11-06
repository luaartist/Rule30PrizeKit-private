# ROADMAP — two levels, and drift rules that keep them apart

Progress is measured by **which quantified obligation is discharged**, not by compiled wrappers, probes,
or tested bits.

## 0. Finish line

`c(t)` = single-seed center bit. Official target `Rule30Prize.Problem1 := ¬ EventuallyPeriodic center`,
i.e. `∀ T, ∀ P > 0, ∃ t ≥ T, c (t+P) ≠ c t`.

**Completion criterion.** The final declaration carries no unresolved mathematical premise:

```lean
theorem problem1_closed : Rule30Prize.Problem1 := ...
```

`OpenHypothesis → Problem1` is a **reduction, not closure**. Same test for any compiled theorem whose
recurrence/support obligation is still a hypothesis. This is the most important line here.

## 1. Two levels — never merge

| level | target | needs |
|---|---|---|
| **L1** | `CQ01Empty` := `¬ FinSupp (Ψ empty)` | driver-specific argument (recurrence **or** support) |
| **L2** | `Rule30Prize.Problem1` | a **uniform all-period** argument |

Current certificate work does **not** strengthen L1's foundations, and this must stay consistent with
the bridge obligation in §1.1: because no theorem yet lets the genuine driver enter the finite-state
model, the correspondence work is not foundational progress on `CQ01Empty` — it is **conditional
infrastructure**. It supplies nothing toward L2's quantifier either.

**Superseded — implications corrected.** Earlier versions of this file wrote
`CQ01Empty ⊂ CQ01 ⊂ period-2 exclusion ⊂ … ⊂ Problem1` as a chain of strict logical implications.
**That is withdrawn: no such chain is established.** It is at best a *task-scope* ordering, and the
symbol `⊂` must not be read as `⟹`. Strictness would need separation arguments, and the
finite-configuration and single-seed quantifiers do not form a linear chain.

The arrows actually supplied by the inspected public source are separate:

```
Q01 ⟹ CQ01 ⟹ CQ01Empty
Q01 ⟹ Q01Gap ⟹ CQ01Empty
CQ01 ⟹ E₂                    (E₂ = exclusion of an eventually 2-periodic CENTER column, single seed)
Problem1 ⟹ E₂
```

**Not** established: `CQ01Empty → CQ01`, `E₂ → CQ01`, `Problem1 → CQ01`. In particular `CQ01Empty`
gives no route back up to `CQ01`.

Also note the stronger identification available: `CQ01` is equivalent to period-2 exclusion for
**every nonzero finite configuration** with arbitrary transient — a *broader* quantifier than
seed-only `E₂`, which is why it must not be silently substituted for it.

### The named bridge obligation

The finite-state correspondence work is conditional on the boundary being eventually periodic, with a
common cutoff and period at every depth. So there is a bridge that must be named and eventually proved:

> **Which theorem, with which premises, allows the actual driver `d(t) = zrow (Ψ empty) (t,1)` to enter
> this finite-state model?**

Until that theorem exists, the whole correspondence branch is a **conditional reconstruction result**,
not progress on `CQ01Empty`. Corollary: no percentage-complete estimate is justified by counting
supporting lemmas. And two substitutions are forbidden — replacing the genuine driver by a periodic
completion of an observed prefix (the completion is periodic by construction, not equal to the driver),
and treating a finite observer driven by an infinite external input as an autonomous finite-state system.


## 2. Frozen — do not reopen

Coordinates and boundary convention; locality and newest-bit cancellation; `selectOutput` / `safe_step` /
`stages` / `limitFree`; the skeleton-only counterexample; the survivor's forced `K = 3`; tail periodicity
at every depth — all compiled per reported kernel runs. Canonical witnesses' repeated post-`146` gap
violations: computed and cross-checked, **not** Lean-proved.

Research value, precisely: **the recurrence proof must use information beyond the even-black skeleton.**
The generic witness does not settle the survivor; `K = 3` does not give unbounded recurrence. Reopen only
to repair an integration defect or invoke a proved lemma — not for more tree statistics.

## 3. Level 1 — two routes, kept separate

**3A recurrence.** `d(t) = zrow (Ψ empty) (t,1)`; prove
`∀ W, ∃ K ≥ W, (recon d (K+1) 1, recon d (K+2) 1, recon d (K+3) 1) = (0,1,0)`.
*Missing discovery:* a driver-specific reason the actual reconstruction cannot eventually avoid `010`.
Finite counts, coin-like distributions, locally safe constructions — none substitute.

**3A is more specific than "eventual periodicity of `d`."** Its target is *recurrent `(0,1,0)` at
reconstruction times `1,1,1`* — a pattern obligation on the depth axis, not a periodicity obligation on
the time axis. Consequence: a generic periodic-boundary theorem (which is what the finite-state branch
supplies) does **not** discharge 3A; an additional theorem is required to convert periodicity into
recurrence of that pattern. Only the *support* formulation is served directly, by
`not_finSupp_Psi_of_eventuallyPeriodic` (eventual periodicity of `u R` ⟹ `¬ FinSupp (Ψ R)`).

**3B support.** Upstream `Rule30GateTrap` gives trap entry at 293, `u_empty 146 = 1`, black gaps
`∈ {3,5}`, and `CQ01Empty_of_Q01Gap`. **`Q01Gap` is open.** This route may prove support without proving
unbounded `010` — do not demand the stronger pattern theorem if another mechanism suffices.

**Acceptance:** `theorem cq01Empty_closed : CQ01Empty := ...`, obligation discharged, not carried.

## 4. Level 2 — all-period interfaces (alternatives, not stages)

**5A seed-specific.** `SeedTraceShiftFree`, with kit equivalence `problem1_iff_seedTraceShiftFree`.
Obligation: *two distinct time-shifts of the seed evolution must eventually differ at the center.*
`EdgeObservable` is a stronger sufficient hypothesis the kit leaves **open**; use it only if it yields a
tractable invariant — being defined is not evidence of being easier.

**5B all-period coupled.** `problem1_of_canonical_CQ` reduces Problem 1 to `CQ ω` for **all** periodic
nonconstant `ω` with `ω 0 = 1`. Parameters explicit: `P > 0`, `ω (t+P) = ω t`, `ω 0 = 1`,
`∃ t, ω t = 0`. *Missing discovery:* a uniform theorem about arbitrary periodic drivers, not a growing
list of finite period checks.

**5A and 5B are alternatives.** An all-period seed-specific argument can bypass `CQ01` entirely; do not
treat `CQ01Empty → CQ01 → 5B` as mandatory.

## 5. Period ledger

| coverage | meaning |
|---|---|
| period 1 | existing partial result |
| `CQ01Empty` | one survivor-support milestone |
| `CQ01` | uniform period-2 exclusion |
| finitely many further periods | partial results |
| every `T`, every `P > 0` | **Problem 1** |

Do not reduce remaining periods to balanced words by assuming Problem 2 — those reductions are
conditional and Problem 2 is open.

## 6. Computation: certificates, never universality

Legitimate: prefix-plus-period state; exact repeated full state; transient and output cycle **including
wraparound windows**; reproducible per-candidate certificates.

Computation can refute an overbroad conjecture or certify a bounded instance. It **cannot** establish a
universal theorem by exhausting periods below a cap. For all-period closure it must expose an argument
**uniform in the unbounded parameters**.

## 7. Drift rules — operational

1. **Name the obligation** being discharged, from §0, before starting.
2. **Acceptance test**: does the result carry an `OpenHypothesis` premise? Then it is a reduction — log it.
3. **No reopening frozen items** for extra statistics.
4. **Label bounded results bounded** at write time, naming class and cutoff.
5. **A null computation is not a barrier** — pre-declare interpretation before running.
6. **Every claim names its class**: skeleton / G1 gap language / G2 trap-path / G3 actual trajectory.
7. **Concentration check**: when work stops changing the answer to "which obligation is discharged," stop
   that line. More ground inside a class is not progress on the quantifier.

## 8. Order from the present position

```text
[FROZEN] skeleton counterexample + survivor K=3 + tail periodicity
        ├─ L1: recurrence OR direct support  →  CQ01Empty        ← milestone
        │                                      → (optional) CQ01
        └─ L2: seed trace shift-freedom OR canonical periodic coupled drivers
                                               → Problem1        ← prize
                                               → independent replay + submission
```

**Warning, which is also the planning principle:** no verified chain says "finish the next finite probe
and Problem 1 follows." The next probe is finished; the next *discovery* is not started. Covering more
ground computationally is a **minimal stake** — it has to be concentrated rather than exhaustive when set
against the larger picture. The unclosed obligation is a uniform infinite argument, and L2 is attempted
only after L1 closes.

## 9. Submission checklist (only after a genuine all-period argument)

Pin kit/toolchain/deps/hashes; clean-checkout build; check exact final type and every explicit premise;
inspect axiom dependencies, reject `sorryAx` and new unproved assumptions; confirm the definitions still
represent the single-seed center column; write the human-readable uniform step; independent verifier
reproduces build and certificates.

## 10. Correction to an earlier claim of mine

I reported `pigeonhole_gen` as absent from the local tree. **It is present** at
`lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean:163`:

```lean
theorem pigeonhole_gen {A : Type} (L : List A) (f : Nat → A) (hf : ∀ m, f m ∈ L) :
    ∃ m n, m < n ∧ n ≤ L.length ∧ f m = f n
```

The absence report was an artifact of `Select-String ... | Select-Object -First 6`: truncation fired
before the search reached the `lean/` subdirectory, so a genuine match was never examined. **A truncated
search is not a search.** Also present locally: `pigeonhole_fin {M} (a : Nat → Fin M)` at
`Rule30FadedMemoryReservoir.lean:642`.

Consequence: **no Mathlib needed.** The list-indexed form takes an explicit `List` of admissible states,
which fits the "enumerate Boolean words of length `T+P`" plan better than a `Fintype` instance would. Its
axiom audit should still be checked — a `Classical.choice` dependency is a record to note, not a gap.

### Provenance wording, corrected

Two of my own formulations were too strong:

- **Push status.** Correct: *present in the local repository but unpushed*, not "only in the working
  tree" — a local commit exists (`e5ca4b1`) while the remote ref remained at `991ee98`.
- **Push diagnosis.** Correct, narrowly: *remote ref update rejected twice with
  `fatal error in commit_refs_rules`; underlying server-side cause not independently established.* The
  error names the failing remote component; it does not certify the stronger exclusions "not content" and
  "not auth", which I had asserted.
- **Inspection vs replay.** `pigeonhole_gen` was independently inspected in public source.
  `pigeonhole_fin` is **user-reported only** and was not independently inspected. Neither source
  inspection nor `#print axioms` output substitutes for independent kernel replay.

### Successor layer — compiled

```lean
abbrev Word (T P : Nat)      := Fin (T + P) → Bool
abbrev ColState (T P : Nat)  := Word T P × Word T P
def sigma (T P : Nat) (hP : 0 < P) (i : Fin (T + P)) : Fin (T + P)
def stepState (T P : Nat) (hP : 0 < P) (S : ColState T P) : ColState T P :=
  (S.2, fun i => xor (S.2 (sigma T P hP i)) (S.2 i || S.1 i))
theorem N_pos (hP : 0 < P) : 0 < T + P
theorem T_lt_N (hP : 0 < P) : T < T + P
theorem sigma_interior (h : i.val + 1 < T + P) : (sigma T P hP i).val = i.val + 1
theorem sigma_last (h : ¬ i.val + 1 < T + P) : (sigma T P hP i).val = T
```

Axioms `[propext, Quot.sound]`, no `sorryAx` (reported compile; not independently replayed).

Using `Fin (T + P)` makes the obligation `σ i < N` automatic — it disappears rather than needing proof.
The named obligations `N > 0` and `T < N` are discharged by `N_pos` and `T_lt_N`, both needing `hP`, which
is exactly why `hP` cannot be inherited from `recon_tail_periodic` (which admits `P = 0`).

**Still not done:** the correspondence `stepState S_k = S_{k+1}` itself, which additionally needs the
decoding lemma (each component recovered at every time from the stored word), the reconstruction
recurrence, and the common tail-period hypothesis. Interior and last-sample cases remain unproved.

**Concentration rule application:** completing correspondence would close a *conditional infrastructure*
obligation. It must **not** be credited against 3A or `CQ01Empty` unless a named theorem connects it to —
and discharges — the genuine-driver requirement.

### Ledger correction — what is inside the finite-state branch

I previously placed collision existence *outside* the finite-state argument alongside the driver bridge.
**That was wrong.** Corrected split:

| obligation | position |
|---|---|
| instantiate decoding for reconstructed columns; sampled equality ⟹ full-column equality | integration **within** the conditional argument |
| enumerate states, prove membership, apply `pigeonhole_gen` | collision existence **within** the finite-state argument |
| combine collision + propagation + decoding into a full-column depth-tail theorem | final conditional assembly |
| establish applicability to the actual driver | **separate** mathematical bridge |
| discharge 3A's recurrent depth-pattern obligation | **separate**, no established connection |

Axiom-free propagation and the generic decoder are *ingredients*; neither is a compiled
reconstruction-specific wrapper.

### Collision existence — interface, and what it does NOT need

```lean
theorem colStateOf_collision (a : Nat → Bool) (T P : Nat) :
    ∃ μ ν, μ < ν ∧ ν ≤ 2 ^ (2 * (T + P)) ∧
      colStateOf a T P μ = colStateOf a T P ν
```

This needs **no `hper`**, **no correspondence**, **no decoder**, and **no `P > 0`**: when `T + P = 0` the
sampled state space has a single element, so a collision exists trivially. Positivity is required by the
successor and decoding layers, not by existence among finite samples. Enumeration target: all pairs of
Boolean words of length `N = T + P`, giving `M = (2^N)^2 = 2^(2N)`.

**Not implemented.** Enumeration completeness, membership (`∀ m, f m ∈ L`), and the Lean pigeonhole
application are all unproved. The cardinality simplification is arithmetic support only.

### Stopping point for the conditional branch

The branch is complete only when assembled into

```
∃ μ d,  0 < d  ∧  ∀ k ≥ μ,  ∀ t,  recon a (k + d) t = recon a k t
```

under the explicit positive-period boundary hypothesis. Assumptions are attributable: finiteness supplies
the sampled collision; `hP` and `hper` make the transition faithful and the decoder valid; correspondence
propagates; decoding transfers to complete temporal columns.

**Concentration rule now binding.** The finite-state infrastructure compiles cleanly and that is not a
reason to extend it. Its next justification must be a named consumer addressing the actual-driver bridge
or another live obligation. Nothing in the decoder update changes `CQ01Empty` or connects this branch to 3A.

### PAUSED — final ledger entry

**Why this is paused, before what is unfinished.** If the missing bridge establishes eventual periodicity of
`u_empty`, the existing support theorem already consumes that premise and yields the required
non-finite-support conclusion. Completing the finite-state assembly would therefore be **unnecessary for
that implication**. Resume only when a named consumer requires its **stronger** conclusion *and* there is a
viable route to its hypotheses.

That distinction is the point of this entry: the branch is not paused because it is unfinished, but because
its completion is currently *unjustified*. An incomplete implementation is a reason to keep working; an
unjustified one is a reason to stop until the justification appears.

**Status: paused** — not failed, not nearly solved. Useful conditional lemmas exist; the obligation capable
of changing L1 remains open.

> Conditional infrastructure partially implemented; reconstruction-specific integration, collision existence,
> and assembly remain unproved. No applicability theorem for the genuine driver is established. Work paused
> pending a named mathematical consumer.

(Replaces my earlier "four-fifths built and zero-fifths applicable", which assigned a percentage to
remaining mathematics with no defined denominator.)

**Wording correction.** Say *the eventual periodicity of `u_empty` remains on the roadmap* — **not** "its
decidability remains where it was". A decision procedure is a separate claim and none has been established
anywhere in this record.

### The missing premise, at the correct type

The applicability obligation for this model is about a **boundary sequence**:

```lean
∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → a (t + P) = a t
```

It is **not** a premise about the whole two-variable evolution `zrow (Ψ empty)` with no column specified.
The bridge must first identify the exact boundary supplied to `recon`, then prove this property for *that*
sequence.

In the sideways construction the boundary is built from the complemented gate sequence, with fixed values
at the alternating time positions. **Complementing does not evade the obligation**: equality of
complemented Boolean values is pointwise equivalent to equality of the originals. That equivalence
establishes no eventual periodicity of `u_empty`. Naming this bridge exposes the unresolved mathematics; it
does not discharge it.

### Consumer test — results BEFORE resuming

The ledger already contains the conditional support interface:

```
EventuallyPeriodic (u empty)  →  ¬ FinSupp (Psi empty)
```

So **if the proposed bridge is simply eventual periodicity of `u_empty`, that support route is already its
named consumer, and completing the finite-state assembly is not necessary for that implication.**

To justify resuming the assembly, two things are required, in this order:

1. a conclusion the assembly supplies that the support route does **not**; and
2. the next theorem that actually consumes that conclusion.

Absent both, the branch stays paused. The two live alternatives are the driver-specific mathematics and 3A
directly — neither of which the finite-state branch touches.

### What would reopen this branch — corrected trigger statuses

These three events have **different** status and must not be flattened into "reasons to resume".

| event | what it warrants |
|---|---|
| a named theorem needs **full-column** depth periodicity, **and** there is a viable route to this branch's hypotheses | potential justification for resuming the assembly |
| `u_empty` is proved **not** eventually periodic | **reassessment of the periodicity route** — not automatic resumption |
| `Rule30GateTrap` becomes available and G2 can be stated | formulating and checking G2 — **not** yet justification for this assembly |

**Why nonperiodicity is not a resumption trigger.** It would make

```
EventuallyPeriodic (u empty)  →  ¬ FinSupp (Psi empty)
```

*unavailable* for establishing its conclusion on this input. It would not refute the implication, and it
would establish neither finite nor non-finite support. `EP → Support` together with `¬ EP` is compatible
with **either** truth value of `Support` — denying the antecedent proves nothing.

More decisively: this branch requires a **periodic-boundary premise** of its own. Nonperiodicity is a
reason to reassess or retire the branch's intended application, not to finish its enumeration. And for the
alternating/complemented encoding, the recorded periodicity transfer must be considered in **both**
directions before treating nonperiodicity as a reopening condition.

**The same consumer test still applies to any trigger**: what conclusion is needed, which theorem consumes
it, and are its premises available? Making a class statable is useful; it is not yet work on this assembly.

Otherwise: paused.

### Precision on "no consumer"

"**No established consumer for the intended application**" is the claim — **not** "these lemmas can never
be useful." The generic results (`collision_propagates` in particular, axiom-free) are reusable
independently of this branch's fate; possible reuse is simply not a justification for *completing* the
branch now.

Pausing asserts a fact about the present ledger, not a claim about future applicability. Resumption
requires the combination already recorded — a named conclusion, a theorem needing it, and a viable route
to the hypotheses — and **mere tractability of the next implementation step is insufficient.**


### What the negative theorem earns — and its exact scope

The session is not just unused lemmas. The skeleton counterexample identifies an **information deficit**:

> a recurrence argument of that form must exploit something **beyond** `d(even) = true` and the
> reconstruction recursion — genuine-driver constraints, or another stronger premise.

Keep that conclusion tied to **the exact counterexample theorem and its quantified recurrence target**.
It excludes that sufficient-premise route. It does **not** exclude every recurrence argument, and it says
nothing against an argument using additional information about the actual sequence.

Likewise, keep *"the survivor forces `K = 3`"* **separate** from 3A unless a compiled theorem actually
connects them. It is an every/eventual distinction, and merging them would be the same conflation this
record has already had to retract once.



| result | axiom status |
|---|---|
| `recon_tail_periodic`, `boundaryOfFree_eventually` | `[propext, Quot.sound]` |
| `stepState_corresponds` | `[propext, Quot.sound]` |
| `collision_propagates` (generic) | **no axioms** |
| `stepState_collision_propagates`, `stepState_periodic_tail` | `[propext, Quot.sound]` |
| `tail_shift`, `tail_periodic_decode` (generic) | `[propext, Quot.sound]` |
| reconstruction-specific decoder wrapper | **not compiled** |
| `colStateOf_collision` | **not implemented** |
| full-column depth-tail assembly | **not implemented** |


