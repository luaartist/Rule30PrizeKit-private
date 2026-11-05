# Section 3 (pool-refinement) status note — `da79745` + `§1q`

Date: 2026-11-03
Base commit: `da79745752fa2a98dc64f31605b17686ee173971` on branch `chair-ladder-2026-10-23`
File: `scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`
New here: `§1q` — logical-status documentation of the three closure targets (3 theorems, 3 `#print axioms` gates).

This note supersedes the §6 section of the `da79745` agent report. That report described the three closure
targets as "a single unresolved structural hypothesis (in three equivalent or parallel forms)". That description
is wrong, and `§1q` now makes the error machine-checkable instead of arguable.

## What is claimed

`§1p` (Theorems 35cj–35cm), independently re-verified:

- **35cj (`activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt`, 9190).** For a sorted pool of candidates all
  `>= 54` that pairwise satisfy `BandAgree W`, every non-minimal candidate is forced into the active light cone via
  `bandAgree_imp_add_twenty_five_lt`, so `|L| - 1 <= |{t in L : W < t}|`. Consequently
  `stepDiscardCount W L <= |L|/2 <= |L| - 1 <= A(W)`: **the active-cone bound is dominated by ordinary majority
  retention at every step.** This is a genuine limitation result and it retires that branch.
- **35ck (`concrete_pool_last_two_to_one_split_under_hcenter`, 9431).** Under `hcenter` the refinement of the
  concrete pool provably passes through a two-element stage and splits `2 -> 1`, and at that split the center is
  false, **both** neighbour columns disagree, and the next centres are recomputed as `xor` of the neighbours.
- **35cl (`obstruction_to_last_two_to_one_split_refutes_periodic_center`, 9542)**, and
  **35cm (`fixed_lag_recurrence_certificate_refutes_periodic_center`, 9582).** Contradiction routers.

`§1q` (new) states the logical shape of all three closure targets explicitly, with `H` = "the center is
`P`-periodic from `T`":

| Theorem | Statement | Axioms |
|---|---|---|
| `periodic_center_imp_not_last_split_obstruction` | `H -> not (final 2->1 split obstruction)` | `[propext, Quot.sound]` |
| `periodic_center_imp_not_cumulativeDiscardCount_bound` | `H -> not (D(K) + 2 <= K)` | `[propext, Quot.sound]` |
| `periodic_center_imp_not_fixed_lag_certificate` | `H -> (FixedLagRecurrenceCertificate -> False)` | `[propext, Quot.sound]` |

**Consequence.** All three targets are *sufficient conditions* for `not H`, not sub-lemmas of it. Each requires an
independent proof of `X`; supplying that proof would establish `not H` outright, i.e. it would constitute a proof of
Problem 1 rather than a step inside this file. Moreover **no lemma in this module can contribute to such a proof**,
because every dynamical lemma here is stated under `hcenter`. That is the accurate criticism of the three routes —
not that they are logically invalid, and not that they are impossible.

## What the `da79745` report got wrong

1. **§6 framing.** Presenting these three as "unresolved hypotheses" without noting that `H` already refutes each of
   them invites the next agent to try to prove a statement the same commit disproves relative to `H`. `§1q` now
   records the shape so the claim cannot be repeated unqualified.
2. **"0 errors, 0 warnings."** True module-locally: 0 `warning:` lines name
   `ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean`. False for the build target: the log contains 13
   `warning:` lines from replayed dependency modules (pre-existing `sorry` in `ProblemTwo_ProbabilityBridge`,
   `NavierStokes_ForcedComputationBridge`, and others).
3. **§4 type error.** The report quoted `structure FixedLagRecurrenceCertificate (c : Int)` and
   `hcert : FixedLagRecurrenceCertificate 1 ∨ FixedLagRecurrenceCertificate (-1)`. The committed structure is
   **non-parameterized** (line 9566) and carries the column disjunction as a *field* (`recurrence`, 9573–9575); the
   theorem takes `(cert : FixedLagRecurrenceCertificate)`. Exact types matter in an audit of this kind.
4. **§2 is correct.** "The active-cone bound alone cannot improve the worst-case cumulative loss bound below
   `K - 1`" is the right reading, and 35cj now proves it.

## Not claimed

- This is **not** progress on Prize Problem 1.
- **No equivalence theorem exists** between `not H` and any of the three targets. The file contains
  sufficient-condition routers (`X -> not H`) only. Statements of the form "Problem 1 is equivalent to X" require
  converse theorems that are not present here.
- The Sub-25 witness mechanism specifically cannot be fed by this construction: under `H` exactly one candidate
  survives to width `U - 25` (35cc: `D = K - 1`), whereas the witness needs two surviving candidates at a common
  width. This is a limitation of *that mechanism*. It is not an impossibility theorem for pool methods in general,
  and it does not show that no future invariant can contradict the forced split.
- The band-agreement deficit at the final split is one column, but the distance to the sub-25 threshold
  (`u - 25 - j`) can be arbitrarily large: `j + 25 < u` does not bound how far below `u - 25` the split sits. The
  one-column picture is a local description, not a measure of the remaining gap.

## Assumption audit to fill for any new target

Do not use a lint that rejects any target `X` for which the file proves `H -> not X`; that would reject every
legitimate contradiction strategy, including the fixed-lag route. Record instead, for each proposed target:

| Audit question | Purpose |
|---|---|
| Under which assumptions is `X` contradicted? | Distinguish conditional from unconditional refutation |
| What new premise or invariant would establish `X`? | Expose the missing research content |
| Does the proposed proof use the desired conclusion or a circular dependency? | Detect actual circularity |
| Is the result sufficient, necessary, or genuinely equivalent? | Prevent inflated roadmap claims |
| What does the new theorem add beyond the existing endpoint? | Separate characterization from progress |

## Current status label

**Blocked** at the discovery of a new structural argument. The reduction and the obstruction characterization are
formalized and axiom-clean; no supplied result establishes a closure hypothesis.

## Next assignment

1. Preserve checkpoint `da79745` and this note; record the active-cone limitation as a negative result.
2. Identify a specific new invariant or recurrence mechanism **not already encoded in the endpoint**.
3. Explain why it constrains the compensating final split (35ck pins that split to: center false, both neighbours
   disagreeing, next centres equal).
4. Test that mechanism before formalizing a large theorem family.
5. If no mechanism is available, report "no closure argument identified" rather than treating further
   characterization as proof completion.

## How to re-verify

From the repository root:

```powershell
Set-Location scratch\placeholder_theoretical_branches_20261101_v1
lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree
```

Expected: `Build completed successfully (20 jobs)`; 0 `warning:` lines naming this file; 0 `sorryAx`; and the
`#print axioms` gates at the end of `§1q` reporting `[propext, Quot.sound]` for the three
`periodic_center_imp_not_*` theorems.

```powershell
Select-String -Path ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean -Pattern '^\s*sorry\s*$'
```

Expected: no matches (0 `sorry` tactics in the module).

## Re-run log

| Date | Who or what ran it | Command | Result | Notes |
|---|---|---|---|---|
| 2026-11-03 | independent audit (Cline) | `lake build ErrorConnector_Section3_GeneralPeriodAndBlockTree` @ `da79745` | `Build completed successfully (20 jobs)` | 0 warnings naming this file; 13 from dependency modules; 0 `sorryAx` |
| 2026-11-03 | independent audit (Cline) | same, after adding `§1q` | `Build completed successfully (20 jobs)` | `§1q` axioms `[propext, Quot.sound]`; one unused-binder warning introduced and fixed |

## Addendum (2026-11-03): attrition is unconditional; the horizon slack is the free parameter

New file: `SlackHorizonProbe.lean` (same directory), verified with
`lake env lean SlackHorizonProbe.lean` — exit 0, axioms `[propext, Quot.sound]`, no `sorryAx`.

```lean
theorem slack_horizon_pair_bound {T P K k t u : Nat}
    (ht : t ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - k) (phaseAlignedPool (max T 54) P K))
    (hu : u ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25 - k) (phaseAlignedPool (max T 54) P K))
    (htu : t < u) :
    ((max T 54) + (K - 1) * P) - k < u

theorem pool_survivor_unique_at_squeeze {T P K t u : Nat}
    (ht : t ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25) (phaseAlignedPool (max T 54) P K))
    (hu : u ∈ refinePoolSteps 0 (((max T 54) + (K - 1) * P) - 25) (phaseAlignedPool (max T 54) P K)) :
    t = u
```

**Consequence that changes the picture.** Neither theorem carries a `hcenter` hypothesis: the proof
uses only the unconditional band invariant (`refinePoolSteps_global_horizon_gap_descent`) plus the
unconditional width law `bandAgree_imp_add_twenty_five_lt`. Hence:

- The module's `35cc` conclusion (`|L_final| = 1`, `D = K - 1`) is a theorem of **pure
  combinatorics**. Its "under a periodic center" framing is unnecessary, and the route through
  `PeriodicCenterSub25Witness` is a detour past an unsatisfiable predicate.
- This means the whole pool-refinement arc carries **no dynamical information about Rule 30**. Its
  only engine is the constant `25`.
- The horizon `U - 25 - k` is a free parameter the module never varied: it only ever evaluates
  `k = 0`, which is exactly the value at which "two survivors" is impossible. At `k = P` the pair
  bound permits up to two survivors, and arithmetic on `phaseAlignedPool` membership then forces
  the larger of any surviving pair to be the pool maximum `U` (this last step is not yet
  formalized).

## Addendum 2 (2026-11-03): §1u retracted and §1v — decimation closes the correction

Two claims in §1u were wrong and are retracted (module line 10361, original text kept verbatim):

1. the subset form quantified **one** false-centre phase — a period block generally has several, and
   the OR equals column `+1` on all of them;
2. it was described as "strictly weaker" — with every phase quantified it is **equivalent** to
   `e.p.(c ∥ r)` by decimation, so it is a restatement of 35dc, not new ground.

The §1u proofs (35db–35dd) are untouched and correct.

§1v adds 35de–35dp, all `0 sorryAx`, `0 Classical.choice`, axioms `[propext, Quot.sound]` except two
which are **0 axioms**:

- 35de/35df — locality radius of column `c` is `|c| + 1`, checked at `c = 0` (radius 1) and `c = 1`
  (radius 2). This is the obstruction in quantitative form.
- 35dg `period_mul_right` and 35dj `exists_covering_period` — the merge of per-residue periods into a
  single `(Q, N)`, done by `Prop`-valued induction on `k < P` carrying `∃ Q N`, combining witnesses
  with `Exists.elim` and multiplying periods. **No function `r ↦ Q_r` is built, hence no choice.**
- 35dh/35di/35dk/35dl — decimation forward, onset re-basing, the general converse (via
  `Nat.div_add_mod` and `Nat.le_div_iff_mul_le`), and the biconditional.
- 35dm–35dp — the corrected iff over **all** false phases and its closure through 35dd.

Obligation status: items 1–9 and 11 proved. Item 10 (uniform-period fallback) was never needed — the
general converse landed — and stays `sorry`'d in `lean_archive/`, outside the module. Item 12
(a `windowWeight` invariant) is **not stated**; no candidate was written down, and guessing one was
not done.

Ten compile failures occurred across the work; **none was a mathematical obstruction**. Each is
recorded with its type (tactic / library gap / syntax-precedence / over-rewriting / substitution) in
`scratch/section3_lever_provenance_20261103_v1/provenance_notes.md`. The two that came closest to
content: the product-of-periods step is exactly where a choice function would have appeared, and the
division/remainder alignment is the only genuinely delicate step (resolved by never substituting `t`
in place).

Status label unchanged: **Blocked** at the discovery of a new structural argument. What §1v adds is
that the correction is now complete and the corrected statement is *sharper*, not easier — 35do is an
iff, so proving it is proving column `−1` periodic. That is the hard core, now stated for every `T`.

