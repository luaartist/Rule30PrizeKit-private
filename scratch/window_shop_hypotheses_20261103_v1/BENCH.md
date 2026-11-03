# Window-shop bench — closure hypotheses

Date: 2026-11-03
Base: `seam-exploration` @ `f43ac85` (module `§1v` complete, 35db–35dp, 0 `sorryAx`, 0 `Classical.choice`)
Companion: `Hypotheses.lean` — every hypothesis below is stated there with `sorry`. That file is a
**bench**, not a result. `sorry` is the point: it lets a hypothesis be stated, type-checked, and
compared against the module before anyone spends a night proving it.

## The structural fact that constrains every candidate

The module already contains an unconditional law:

```
bandAgree_imp_add_twenty_five_lt : BandAgree W t u → t < u → 54 ≤ u → W + 25 < u
```

and its corollary `not_periodicCenterSub25Witness : ¬(∃ W t u, BandAgree W t u ∧ u ≤ W + 25)`,
which holds with **no hypotheses at all**. Consequence, and it kills the obvious moonshot:

> Any hypothesis of the form "periodicity forces rows to agree past width `u − 25`" is
> **immediately self-defeating**: it would make `hcenter` false by an already-proved theorem. Such a
> hypothesis is not a new lever — it *is* the target, restated.

So the bench must not contain "force agreement past the threshold". The remaining openings are laws
about **a single point** (the pool survivor), about **complexity**, or about **rank**. Perplexity's
survey (2026-11-03) agrees: no known result improves on Jen's adjacent-column barrier, and the two
genuine openings are a centre-specific complexity bound or an algebraic argument converting the
diagonal rigidity into a contradiction.

## Bench

| id | hypothesis | shape | why it might close | kill criterion | status |
|---|---|---|---|---|---|
| H1 | `survivor_law` | `hcenter` forces a structural property `Q` on the unique pool survivor, and `Q` is impossible | §1t showed the pool collapses to one point; a law about that *point* is not implied by the rigidity law | if `Q` is equivalent to `¬hcenter`, it is a restatement | stated, `sorry` |
| H2 | `false_phase_complexity` | on a false phase, `n ↦ cell (T+r+nP) 1` has factor complexity `p(n) > n` for some `n` unless it is e.p. | this is exactly the decimated form of 35do; Morse–Hedlund turns complexity into eventual periodicity | needs a complexity *lower* bound nobody has | stated, `sorry` |
| H3 | `rank_deficiency` | a GF(2) rank inequality over the diagonal-agreement matrix, contradicting the `u−25` rigidity | Perplexity calls this "the most concrete algebraic avenue" | the OR term is nonlinear, so agreement is not linear over GF(2) without a new bridge | stated as a `def`, no proof attempted |
| H4 | `one_free_bit` | if the centre block has exactly one false phase, column `−1` is eventually periodic | one free residue class per period might be too little to carry aperiodicity | Perplexity: sparse-defect arguments need bounded gaps / uniform control, which unbounded defect radius denies | stated, `sorry` |
| H5 | `no_unbounded_radius` | the locality radius of some column is bounded | would immediately give finite-state closure of the seam | **false as stated** — radius is `\|c\|+1` (35de/35df); recorded so it is not re-proposed | stated `sorry`, marked DEAD |

## Deliberately excluded (and why), so they are not re-proposed

- "Force agreement past width `u−25`" — self-defeating, see above.
- "Column `+1` is eventually periodic" — killed by `not_adjacent` immediately; it is already known false under `hcenter`.
- "Column `+1` is eventually periodic on one false phase" — retracted in `§1u`; the correct form quantifies **all** phases (35do) and is an iff.
- "Find a fixed-lag recurrence certificate" — `§1u` 35cm gives `hcenter ∧ cert → False`, and no candidate object exists; constructing one needs the same missing ingredient.

## How to use the bench

1. State the hypothesis in `Hypotheses.lean` with `sorry`; type-check it (`lake env lean Hypotheses.lean`).
2. Check it is not equivalent to `¬hcenter`: if `hcenter → H` and `H → ¬hcenter` are both immediate from the module, it is a restatement, not a lever.
3. Only then attempt a proof. If it stalls, record the exact goal state here and keep the `sorry`.

Nothing in this folder is imported by the module or the lakefile. It is a window, not a wing.

## Review response (2026-11-03) — three items accepted, one fixed in-flight

An external review raised six points. Status of each.

### 1. "GitHub returned no commit / 404 on the branch" — correct, and it was my gap

Verified locally: `git ls-remote --heads origin` listed only `main`, `chair-ladder-2026-10-23`,
`delta5-status-note-2026-10-27`, `repair-theorems-171-173`. `git branch -r --contains 992df50` returned
**empty**. The commits were local only and the branch had never been pushed, so remote inspection was
impossible. This was a process gap, not a falsification — the plan said "push if remote review is
intended" and the push was skipped. **Fixed: `seam-exploration` is now pushed.**

### 2. The Sub-25 exclusion — my wording was wrong, the reviewer is right

The paragraph above headed "The structural fact that constrains every candidate" overstated its case
when it said such a hypothesis "cannot work as a lever". Superseded by:

> A hypothesis `H` implying an object provably non-existent unconditionally is a **valid**
> architecture: `H ∧ (⊢ ¬∃W)` yields `¬H`. But because the consequent is false with no hypotheses,
> `H → ∃W` is equivalent to `¬H`, so the implication is **vacuous** and supplies no mechanism.
> Reintroduce only with a specific new structural argument that constructs the witness, or with a
> different obstruction that does not route through the Sub-25 tuple.

Proof-theoretic status: not illegitimate, uninformative — "vacuous truth", not "bad reduction". This
is the **second** time this project made the same error (first: `hObstruct` in `§1p`, conceded the same
way). The lesson is now recorded twice: *a sufficient condition is not disqualified by having a false
consequent; it is disqualified only by having no mechanism.*

### 3. H2 is refuted as stated — accepted

The reviewer's counterexample stands and Perplexity confirms it: `b(n) = 1` iff `n` is a perfect square
is not eventually periodic, yet its `1`-runs have length 1, so `HasArbitraryLongRuns b` is false.
Hence `e.p.(f) ∨ HasArbitraryLongRuns(f)` is **not** a dichotomy for Boolean sequences; my proxy was
wrong. The arithmetic is elementary: consecutive square gaps are `2k + 1`, so gaps are unbounded while
runs stay at length 1.

The correct dichotomy is Morse–Hedlund's contrapositive (confirmed): for a one-sided word over a finite
alphabet, `e.p.(f) ∨ ∀ n, p(n) > n` with `p` the factor complexity. That is a genuine theorem and the
right bench entry; the open work then becomes *which branch*, not *whether the dichotomy holds*.

### 4. H4's induced recurrence — derived, and it kills the naive finite-state hope

With a single false phase `r0`, sample `u n = cell (T + r0 + n*P) 1`. Over one period the update of `u`
is **not** closed on `u`:

- Rule 30 has locality radius `1` per step, so iterating `P` steps gives dependence radius `P`
  (finite propagation speed / light cone; confirmed).
- Hence `u (n+1)` depends on the window `{i : |i − 1| ≤ P}` at time `T + r0 + n*P` — columns
  `1 − P … 1 + P`.
- Over `n` periods the required window is radius `1 + n*P`.

So the free information is **not** concentrated in one phase: it leaks outward at one column per step,
exactly as `windowRadius c = |c| + 1` (35de/35df) states. There is no finite memory in this sampling,
and the naive finite-state argument for the one-free-bit case is dead.

Sharpened question, replacing "make H4 the next deliverable": *does the single-seed evolution impose
any relation among columns `2 … 1 + P` over one period that closes the recurrence without them?* If
yes, H4 lives. If no, H4 is a restatement of the original gap.

### 5. Reusable techniques — extraction record required

Accepted without reservation. Repository names are not evidence. Every borrowed technique now needs:
source (repo, commit, path) · complete statement · which hypotheses the Rule 30 objects satisfy ·
explicit bridge · residual obligation. Applied to `Lean4-Automata` (root looked like proof-processing
infrastructure, not a CA theorem library), to `openai-math` (404 at the stated path — needs re-checking
before any claim), and to the earlier flavour-mathematics note (E1–E3), where only relations stateable
and checkable as mathematics were kept.

### 6. `sorry`-bearing declarations stay out of the trusted chain

Already true, now explicit: `Hypotheses.lean` is not imported by the module and not in
`defaultTargets`. Its two `sorry`s verify **elaboration** of the statements, nothing more. The module
remains `0 sorryAx`, `0 Classical.choice`.

### H2 status after this review

**DEMOTED.** It is not a dichotomy; it is a substantial unproved conjecture whose missing ingredient is
a Rule-30-specific lemma excluding "nonperiodic with bounded runs". Replacement entry: the
Morse–Hedlund form `e.p.(f) ∨ ∀ n, p(n) > n`, which is true abstractly, with the open obligation being
that under `hcenter` the second branch cannot hold.
