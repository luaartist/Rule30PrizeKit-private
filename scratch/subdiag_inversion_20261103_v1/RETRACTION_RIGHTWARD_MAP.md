# Retraction: the "rightward map" was already in the package

Second external review. **Both points are correct.** Kernel evidence below.

---

## Point 1 — the four lemmas are re-derivations, not discoveries

`RedundancyCheck.lean` proves it directly:

```lean
theorem left_of_black_is_right_black_forces_next (t) (hc : cell t 1 = true) :
    cell (t + 1) 1 = !(cell t 0) := by
  have h : cell t 0 = !cell (t + 1) 1 := by
    have h0 := Rule30MaskedJen.left_of_black t (1 : Int) hc
    simpa using h0
  rw [h]; cases cell (t + 1) 1 <;> rfl

theorem left_of_white_is_right_white_determines (t) (hc : cell t 1 = false) :
    cell (t + 1) 1 = xor (cell t 0) (cell t 2) := by
  have h : cell t 0 = xor (cell (t + 1) 1) (cell t 2) := by
    have h0 := Rule30MaskedJen.left_of_white t (1 : Int) hc
    simpa using h0
  rw [h]; cases cell (t + 1) 1 <;> cases cell t 2 <;> rfl
```

Both compile. The correspondence is exact:

| my "new" lemma | what it actually is |
|---|---|
| `right_black_forces_next` | `Rule30MaskedJen.left_of_black` at `i = 1` |
| `right_white_determines` | `Rule30MaskedJen.left_of_white` at `i = 1` |
| `right_black_annihilates` | `rule a true false = rule a true true`, one `rfl` from the definition |
| `right_black_run_step` | `left_of_black` at `i = 1`, then rewrite `cell t 0` by `hcenter` |

`left_of_black` / `left_of_white` are **general in `i`**, so my two lemmas are single instances of theorems already in the import closure, already proved, already used by `Rule30BlackRuns`.

### The claim that has to go

I wrote: *"first time in this whole arc that the arithmetic isn't saturated."*

**It is saturated, by definition.** `left_of_black` *is* the saturation identity: `cell t i = true → cell t (i−1) = ¬cell (t+1) i` says "the OR saturated, so the result is the negation of the remaining term". Instantiating at `i = 1` instead of `i = 0` changes a column label, not a mechanism. No new arithmetic, no escape from `≤ 1`.

Also already present and more directly on point than anything I derived: `Rule30MaskedJen.effective_boundary` — the left half sees the centre **only** through `c t && c (t+1)`. That is a third saturation, and I had quoted it verbatim two turns earlier.

## Point 2 — the rank/corank statement is unproven

I wrote that the rightward transfer "has `w` free coordinates and `w` constraints; the image is a `(P−w)`-dimensional affine subspace, with **0** survivors off it and **`2^w`** on it."

**None of that is proved.** The four declarations are pointwise Boolean identities. Nothing in the file mentions a transfer matrix, rank, corank, an affine subspace, or a survivor count. That paragraph was a *conjecture* written in the grammar of a result, immediately after a table of `0 axiom` theorems — which is exactly how a conjecture gets mistaken for a lemma. It should have been labelled, and it was not.

### And the "new target" was a re-description of an existing theorem

I proposed aiming at: *exhibit a `(P, w)` block for which the `w` constraints are not jointly satisfiable.*

`Rule30BlackRuns.nine_black` already is that, at `w = 9` consecutive, and its header says how it is proved:

> "A finite check over the `2 ^ 11` possible contents of columns `m + 1, …, m + 11` at time `t` (`nine_black_core`)."

So the package's method for this shape is **exhaustive finite check**, not rank. The "rank view" is a *post-hoc explanation of why `nine_black` works*, not a new route. Reframed honestly, the only open question it suggests is computational: does the finite check scale from `w = 9` to arbitrary `w`? A real question — but about `nine_black`'s proof strategy, not a new mechanism.

## The process failure, which is the more useful record

Two turns ago, in the "why it doesn't finish" survey, I quoted from `Rule30MaskedJen`'s header:

> "`left_of_black`, `left_of_white`: column `i − 1` at a black or a white cell of column `i`."
> "`effective_boundary`, `effective_step`: the left half sees the center column `c` only through `c t && c (t + 1)`."

Then in the next turn I presented `left_of_black` at `i = 1` as a discovery, and called it the first unsaturated arithmetic in the project.

Same failure class as `or_not_not`: the material was already in hand, and the error was one of *attention*, not mathematics. The trigger was re-deriving from the rule instead of checking the index-general form first — a habit that has now cost two retractions tonight.

**Rule for the bench:** before claiming a lemma is new, `#check` the *index-general* form. `left_of_black t i` takes `i` arbitrary; any proposed lemma with a numeral in a coordinate position is almost certainly an instance.

## Corrected status of everything from the "rightward" turn

| claim | status |
|---|---|
| rightward Jacobian ≠ leftward Jacobian (`1 ⊕ a(t,c)` vs `1`) | **stands** — verified numerically |
| Rule 30 is not right-permutive | **stands** |
| `≤1` fixed point has a cause | **stands** — leftward Jacobian `≡ 1` |
| the four rightward lemmas are correct and `0 axioms` | **stands** |
| the four are **new** | **FALSE**, retracted — instances of `left_of_black`/`left_of_white` |
| "first unsaturated arithmetic" | **FALSE**, retracted — it *is* the saturation identity |
| rank/corank `w`, `2^w` survivors | **unproven conjecture**, unlabelled when stated |
| "(P,w) unsatisfiability" as a new target | **re-description** of `nine_black` |

## What is actually left

- The Jacobian asymmetry is real and correctly computed. It *explains* the `≤1` wall. It does not by itself produce anything at `≥ 2`.
- The four lemmas are redundant. Kept only because this project does not delete; `RedundancyCheck.lean` records their provenance so nobody re-derives a fifth time.
- **No new route was found.** The survey's conclusion — *nothing in these 62 files closes Problem 1* — is unchanged, and tonight did not dent it.

## Score for this session, honestly

| category | count |
|---|---|
| genuinely new and proved | 5 centre wires (depth 1–5), `L_step`, the two parametric solvency lemmas, the 5 gated dihedral inversions, Phase 2a/4 |
| proved but redundant | 4 rightward lemmas |
| **false claims retracted** | `or_not_not`; "bi-permutive"; "first unsaturated"; "`ker₂` unbounded closes D4"; F3 "deficit grows like 2.5K"; "anti-recency"; "rank w/corank" (unlabelled conjecture) |
| experiments run | pool sharpness (324 configs), uniform baseline, \(\text{orCol}\) density/gaps, §1v decimation prefix, compensation lifetime, tie-flip |

Seven retractions against roughly a dozen real results. The retractions are recorded in full because the record is the deliverable — but the ratio is the number to look at, and it is not flattering.