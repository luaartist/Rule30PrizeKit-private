# Window-shop bench — closure hypotheses

Date: 2026-11-03
Base: `seam-exploration` @ `65f9faf` (module `§1v` complete, 35db–35dp, 0 `sorryAx`, 0 `Classical.choice`)
Companion: `Hypotheses.lean` — every open hypothesis below is stated there with `sorry`, alongside the
constructive (`0 Classical.choice`) 4-item `RightSpecial` port from `WordsAutomata.lean:434–477`.
That file is a **bench**, not a result. `sorry` is the point: it lets a hypothesis be stated,
type-checked, and compared against the module before anyone spends a night proving it.

## The structural fact that constrains every candidate

The module already contains an unconditional law:

```
bandAgree_imp_add_twenty_five_lt : BandAgree W t u → t < u → 54 ≤ u → W + 25 < u
```

and its corollary `not_periodicCenterSub25Witness : ¬(∃ W t u, BandAgree W t u ∧ u ≤ W + 25)`,
which holds with **no hypotheses at all**. Consequence, and it kills the obvious moonshot:

> A hypothesis `H` implying an object provably non-existent unconditionally is a **valid**
> architecture: `H ∧ (⊢ ¬∃W)` yields `¬H`. But because the consequent is false with no hypotheses,
> `H → ∃W` is equivalent to `¬H`, so the implication is **vacuous** and supplies no mechanism.
> Reintroduce only with a specific new structural argument that constructs the witness, or with a
> different obstruction that does not route through the Sub-25 tuple.

So the bench must not contain unmotivated "force agreement past the threshold" statements. The
remaining openings are laws about **a single point** (the pool survivor), about **complexity /
right-special factors**, or about **rank**. Perplexity's survey (2026-11-03) agrees: no known result
improves on Jen's adjacent-column barrier, and the two genuine openings are a centre-specific
complexity bound or an algebraic argument converting the diagonal rigidity into a contradiction.

## Bench

| id | hypothesis | shape | why it might close | kill criterion | status |
|---|---|---|---|---|---|
| H1 | `survivor_law` | `hcenter` forces a structural property `Q` on the unique pool survivor, and `Q` is impossible | §1t showed the pool collapses to one point; a law about that *point* is not implied by the rigidity law | if `Q` is equivalent to `¬hcenter`, it is a restatement | template proved (`0 sorryAx`) |
| H2 | `false_phase_rightSpecial` | on a false phase, `m ↦ cell (T+r+mP) 1` either has some length `n` with no `RightSpecial` factor (hence e.p., proved constructively) or has a `RightSpecial` factor of every length `n` | replaces the refuted run-length proxy (`HasArbitraryLongRuns`) with the cardinality-free Morse–Hedlund / Cassaigne right-special form (`WordsAutomata.lean:434–488`) | forward closure (`¬∃ right-special` $\Rightarrow$ `e.p.` $\Rightarrow$ `False` via 35dp) is proved (`0 sorryAx`, `0 Classical.choice`); excluding the right-special-at-all-lengths branch requires a Rule-30 complexity bound | forward direction **PROVED** (`0 Classical.choice`); full iff & dichotomy on bench (`sorry`, classical source `WordsAutomata.lean:471`) |
| H3 | `rank_deficiency` | a GF(2) rank inequality over the diagonal-agreement matrix, contradicting the `u−25` rigidity | Perplexity calls this "the most concrete algebraic avenue" | the OR term is nonlinear, so agreement is not linear over GF(2) without a new bridge | stated as a `def`, no proof attempted |
| H4 | `one_free_bit` | if the centre block has exactly one false phase, column `−1` is eventually periodic | one free residue class per period might be too little to carry aperiodicity | light-cone leak (`windowRadius c = \|c\| + 1`, 35de/35df) makes radius over $n$ periods $1 + nP$; survives only if single-seed evolution imposes a relation among columns `2 … 1 + P` over one period | stated, `sorry` |
| H5 | `no_unbounded_radius` | the locality radius of some column is bounded | would immediately give finite-state closure of the seam | **false as stated** — radius is `\|c\|+1` (35de/35df); recorded so it is not re-proposed | comment only, marked DEAD |

## Extraction Record — Constructive `RightSpecial` Port (`Hypotheses.lean`)

Per §5 of the review response, every borrowed technique is recorded with its 5 mandatory fields:

| source (repo · commit · path) | complete statement | assumptions | bridge to `ErrorConnector_Section3` | residual obligation |
|---|---|---|---|---|
| `Rule30PrizeKit-private` · `65f9faf` · `equivalents/Rule30Equivalents/WordsAutomata.lean:434–444` | `def OccursThen (b : Nat → Bool) (w : List Bool) (a : Bool) : Prop := ∃ i, (∀ j (hj : j < w.length), b (i + j) = w[j]) ∧ b (i + w.length) = a`<br>`def RightSpecial (b : Nat → Bool) (w : List Bool) : Prop := OccursThen b w false ∧ OccursThen b w true`<br>`theorem occursThen_ofFn (b : Nat → Bool) (i n : Nat) : OccursThen b (List.ofFn fun j : Fin n => b (i + j.val)) (b (i + n))` | None (`[propext]` only, `0 Classical.choice`, `0 Quot.sound`, pure `Init.Data.List.OfFn`) | Instantiates `b := fun m => cell (T + r + m * P) 1` on any false phase `r < P` | None for the definitions and window-occurrence witness |
| `Rule30PrizeKit-private` · `65f9faf` · `equivalents/Rule30Equivalents/WordsAutomata.lean:448–468` | `theorem determined_of_not_rightSpecial {b : Nat → Bool} {n : Nat} (h : ¬ ∃ w : List Bool, w.length = n ∧ RightSpecial b w) {i i' : Nat} (hw : ∀ j < n, b (i + j) = b (i' + j)) : b (i + n) = b (i' + n)` | `h : ¬ ∃ w, w.length = n ∧ RightSpecial b w` and window agreement `hw` (`[propext]` only, `0 Classical.choice`; `by_contra` at line 451 eliminated by prior `cases b (i + n) <;> cases b (i' + n)`) | `predictiveWindow_of_not_rightSpecial` wraps this in 1 line into `Rule30GeneralPeriod.PredictiveWindow b 0 n` (`Rule30PredictiveWindow.lean:22`, `[propext]` only) | Proving `¬ ∃ w, w.length = n ∧ RightSpecial (fun m => cell (T + r + m * P) 1) w` under `hcenter` |
| `Rule30PrizeKit-private` · `65f9faf` · `scratch/general_period_proof_20261030_v1/Rule30PredictiveWindow.lean:43` & `equivalents/Rule30Equivalents/WordsAutomata.lean:471–484` | `theorem eventuallyPeriodic_of_not_rightSpecial {b : Nat → Bool} {n : Nat} (h : ¬ ∃ w : List Bool, w.length = n ∧ RightSpecial b w) : EventuallyPeriodic b` | `h : ¬ ∃ w, w.length = n ∧ RightSpecial b w` (via `eventuallyPeriodic_of_predictive_window` + `Rule30Jen.pigeonhole`) | Feeds directly into Theorem 35dp (`false_of_false_phases_decimated`) when quantified over all false phases `r < P` | Converse direction (`EventuallyPeriodic b → ∃ n, ¬ ∃ w, w.length = n ∧ RightSpecial b w`) uses `ShiftOrbit.eventuallyPeriodic_iff_exists_ncard_factors_succ_le` in `WordsAutomata.lean:471–484` and stays cited as a classical `sorry` on the bench |
| `Rule30PrizeKit-private` · `65f9faf` · `scratch/placeholder_theoretical_branches_20261101_v1/ErrorConnector_Section3_GeneralPeriodAndBlockTree.lean:10473,10715,10755` | `theorem one_free_bit_iff_decimated_col_plus_one` & `theorem not_eventuallyPeriodic_decimated_of_one_free_bit` | `0 < P`, `hcenter`, and uniqueness of the false phase `huniq : ∀ r' < P, cell (T + r') 0 = false → r' = r` (`[propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice`) | **Verdict: `restatement` (vocabulary specialization of `35dc` + `35do` + `35dp`, not a new lever)** — collapses `∀ r' < P` to the single sequence `fun m => cell (T + r + m * P) 1` | Proving that single-seed evolution imposes a relation among columns `2 … 1 + P` over one period that contradicts `¬ EventuallyPeriodic (fun m => cell (T + r + m * P) 1)` |

## Deliberately excluded (and why), so they are not re-proposed

- "Force agreement past width `u−25`" — vacuous without a mechanism (`H → ∃W` is equivalent to `¬H`), see above.
- "Column `+1` is eventually periodic" — killed by `not_adjacent` immediately; it is already known false under `hcenter`.
- "Column `+1` is eventually periodic on one false phase" — retracted in `§1u`; the correct form quantifies **all** phases (35do) and is an iff.
- "Find a fixed-lag recurrence certificate" — `§1u` 35cm gives `hcenter ∧ cert → False`, and no candidate object exists; constructing one needs the same missing ingredient.

## How to use the bench

1. State the hypothesis in `Hypotheses.lean` with `sorry`; type-check it (`lake env lean ../window_shop_hypotheses_20261103_v1/Hypotheses.lean` from `scratch/placeholder_theoretical_branches_20261101_v1`).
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

### 3. H2 is refuted as stated — accepted, and `RightSpecial` port completed

The reviewer's counterexample stands and Perplexity confirms it: `b(n) = 1` iff `n` is a perfect square
is not eventually periodic, yet its `1`-runs have length 1, so `HasArbitraryLongRuns b` is false.
Hence `e.p.(f) ∨ HasArbitraryLongRuns(f)` is **not** a dichotomy for Boolean sequences; my proxy was
wrong. The arithmetic is elementary: consecutive square gaps are `2k + 1`, so gaps are unbounded while
runs stay at length 1.

Rather than building a Mathlib-heavy `factorCount` library, `equivalents/Rule30Equivalents/WordsAutomata.lean:434–488`
already owns the cardinality-free right-special factor formulation (`OccursThen`, `RightSpecial`,
`determined_of_not_rightSpecial`, `not_eventuallyPeriodic_iff_rightSpecial`). We ported the 4-item
constructive forward core into `Hypotheses.lean` (`0 sorryAx`, `0 Classical.choice`, with
`occursThen_ofFn`, `determined_of_not_rightSpecial`, and `predictiveWindow_of_not_rightSpecial` landing
at **`0 axioms`** and `pigeonhole_constructive` / `eventuallyPeriodic_of_not_rightSpecial` /
`false_of_false_phases_not_rightSpecial` landing at **`[propext]`**), while keeping the full classical
biconditional on the bench with `sorry` citing `WordsAutomata.lean:471`.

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
infrastructure, not a CA theorem library), to `openai-math` (local folder `c:\Users\walla\source\repos\openai-math`
exists, remote `luaartist/openai-math` is 404), and to the `WordsAutomata.lean:434–477` constructive port
in the Extraction Record table above.

### 6. `sorry`-bearing declarations stay out of the trusted chain

Already true, now explicit: `Hypotheses.lean` is not imported by the module and not in
`defaultTargets`. Its `sorry`s verify **elaboration** of the bench statements, nothing more. The module
remains `0 sorryAx`, `0 Classical.choice`.

---

## Bench additions (2026-11-03) — from the survivor-evolution trace

Fourteen configurations of `refinePoolSteps 0 W (phaseAlignedPool t0 P K)` were traced step by step and independently replicated 14/14 (see `../slack_horizon_sharpness_20261103_v1/AUDIT.md` §A6). Three bench items follow, two of them refutations.

| id | hypothesis / framing | status | kill criterion |
|---|---|---|---|
| **H6** | the pool theorems' horizon `U − 25` is the scale at which the behaviour lives | **REFUTED as framing** (observational) | collapse at `first_1_W ∈ [2,8]` vs horizon `[38,113]`; pool is a singleton 30–105 columns early. Any pool theorem must state its width relative to the **collapse width**, not to `U − 25` |
| **H7** | survival favours the most recent candidate, so a survivor law could key on `U` | **REFUTED** | `u = U` in only **5/14**; deficit `0…36`; row 1's survivor is `60`, third of four. `slack_horizon_at_k_eq_P_forces_u_eq_U` is vacuous here (only one survivor). A survivor law must key on the seam bits, not on pool position |
| **H8** | a survivor theorem can be stated today | **BLOCKED: vocabulary, not mathematics** | the module defines none of: *collapse width* (`least W, \|refinePoolSteps 0 W L0\| = 1`), *the survivor* as a function of `(t0,P,K)`, *the deficit* `U − u`. Define these three first; a theorem about an undefined object is a wish |

### Consequence for H4 — the framing must be re-based

H4's "single free phase" picture implicitly assumed the surviving candidate is the recent one, so that the free phase and the surviving time coincide. H7 shows they generally do not: the survivor is decided by `cell(·, −1), cell(·, −2), …` at the candidate times, at width 2–8, and it is the **third of four** in the cleanest case.

So the H4 question — *does the single-seed evolution impose a relation on columns `2 … 1+P` over one period that closes the recurrence on `u_n = cell(T+r+nP, 1)`?* — survives, but it can no longer be motivated by "the free information sits in one phase". It has to be asked on its own terms: `u_n` is one of the two boundary inputs to the seam, and the question is whether its `P`-step update closes.

### What the trace does **not** license

- It does not show the pool route is closed under `hcenter` — these are observations of the real orbit at chosen times, not an infinite-tail periodic centre.
- It does not show "chaos". The excess over `⌈log₂ K⌉` is 0–5, which is counting plus a little; no entropy claim is supported.
- It does not show every compression is impossible — only that the *naive* finite-state argument needs a causal window of `1 + nP`.

### New connectors recorded

`EC-HORIZON-DECORATION`, `EC-RECENCY`, `EC-VOCABULARY-GAP`, `EC-SIM-CASE` — consolidated in `../slack_horizon_sharpness_20261103_v1/EC_LEDGER.md`, alongside the pre-existing `EC-DF-1..3`, `EC-POOL-DIRECTION` and `EC-INWARD-BRIDGE`. That ledger is append-only; these entries were added, nothing was rewritten.
