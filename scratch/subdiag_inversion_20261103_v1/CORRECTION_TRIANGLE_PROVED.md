# CORRECTION — the triangle IS proved. My Q3 diagnosis was wrong.

`TriangleProved.lean` and `CenterWireScratch.lean` compile with **`0 sorryAx`, `0 Classical.choice`, `[propext, Quot.sound]`.**

```
TriangleProved.lean:
neg_true_succ            does not depend on any axioms
neg_true_or_prev         does not depend on any axioms
L_step                   [propext, Quot.sound]
triangle_zero            does not depend on any axioms
triangle_one             does not depend on any axioms
tri_pair                 [propext, Quot.sound]
triangle_depth           [propext, Quot.sound]
triangle_aux_recovered   [propext, Quot.sound]
triangle_depth_general   [propext, Quot.sound]

CenterWireScratch.lean:
true_run_left_triangle             [propext, Quot.sound]
hcenter_forces_left_depth_periodic [propext, Quot.sound]
```

Verify:
- `lake env lean ..\subdiag_inversion_20261103_v1\TriangleProved.lean`
- `lake env lean ..\subdiag_inversion_20261103_v1\CenterWireScratch.lean`
from `scratch/placeholder_theoretical_branches_20261101_v1`.

---

## What I got wrong

In `TRIANGLE_AUX_FIVE_QUESTIONS.md` Q3 I wrote that the recursion is **not well-founded on depth**,
and that "the measure is distance to the left boundary". **That is false.** I read `L_step` in the
forward-time direction:

```
L (k+1) (s+1) = L (k+2) s ⊕ (L (k+1) s ∨ L k s)
   →  "proving depth d at time s needs depth d+1 at time s−1"     ← MY ERROR
```

The correct move is to **solve the step for its deeper input**:

```
L (k+2) s = L (k+1) (s+1) ⊕ ( L (k+1) s ∨ L k s )
```

which needs only depths `k` and `k+1` at times `s` and `s+1` — **shallower**. Depth is therefore a
valid induction parameter, exactly as the reviewer said.

Three claims of mine that must be struck:

- ~~"the statement is unprovable regardless of tactics"~~ — it is proved, above.
- ~~"every leftward-wire argument terminates at the exterior boundary"~~ — this one does not; it
  terminates on depth.
- ~~"the run length is necessarily the induction's termination measure"~~ — the run length is the
  hypothesis' size, and the induction is on depth. The run supplies sub-runs at `s` and `s+1`.

*(Additional syntax note on `InductionAttempt.lean`: the rewrite failure at line 97 in `InductionAttempt.lean` was also compounded by Lean 4 operator precedence — `||` has precedence 30 < `=` precedence 50, so `neg (k + 1) true || neg k true = true` at line 30 parsed as `neg (k + 1) true || decide (neg k true = true) = true`.)*

## The proof shape, for the record

`q_d := neg d true` (true for even `d`, false for odd). Claim:
`(∀ i ≤ d, cell (s+i) 0 = true) → L d s = q_d` (`triangle_depth`), and more generally without
constraining the endpoint `i = d`:
`(∀ i < d, cell (s+i) 0 = true) → L d s = neg d (cell (s+d) 0)` (`triangle_depth_general`).

- **`d = 0`** — `L 0 s = cell s 0 = neg 0 (cell (s+0) 0)`.
- **`d = 1`** — `rule (L 1 s) true (cell s 1) = ¬L 1 s = cell (s+1) 0` ⟹ `L 1 s = !(cell (s+1) 0) = neg 1 (cell (s+1) 0)`.
- **step `d, d+1 → d+2`** — from a run through `s+d+1`, the IH applies to sub-runs and gives
  `L d s = q_d`, `L (d+1) s = q_{d+1}`, `L (d+1) (s+1) = neg (d+1) (cell (s+d+2) 0)`. Since
  consecutive `q` values are complements, `q_{d+1} ∨ q_d = true`, so

  ```
  neg (d+1) (cell (s+d+2) 0) = L (d+2) s ⊕ true = ¬ L (d+2) s
    ⟹ L (d+2) s = neg (d+2) (cell (s+d+2) 0)
  ```

In Lean the induction carries **two consecutive levels at once** (`tri_pair : ∀ d, Tri d ∧ Tri (d+1)`
and `triGen_pair : ∀ d, TriGen d ∧ TriGen (d+1)`) so the `d+2` step has both `d` and `d+1` available.
`Nat.strong_induction_on` is Mathlib, hence the pair-form; it is equivalent and stays core-only.
Note also the connection to `Rule30DrivenLeft.alt_fixed`: for an infinite all-true driver `c ≡ true`,
 the alternating half-configuration `alt p = decide (p % 2 = 0)` is a fixed point of `L (fun _ => true)`;
`triangle_depth` is the finite-run, single-orbit local light-cone version of that fixed-point law.

## Two further corrections from the review, both accepted

**"Five instances do not establish the general theorem."** Correct. `d = 1…5` do not imply all `d`.
`triangle_depth` and `triangle_depth_general` are genuinely uniform statements. My "no new
mathematical content beyond the five cases" was unjustified — it is a modest uniform extension, and it
now exists.

**"A one-orbit theorem can carry an incompatibility."** Correct, and my framing was wrong.
Seed-sensitivity is a property of the **assumptions and information used**, not of how many orbits
appear in the statement. Two theorems about the same orbit can force the same cell true and false.
`permutive_aux`'s two-seed shape is convenient, not mandatory.

## What the review's own table says, and I agree

| Question | Status |
|---|---|
| Is the triangle statement mathematically provable? | **Yes** — proved in `TriangleProved.lean` and `CenterWireScratch.lean` |
| Has it been independently kernel-checked here? | **Yes** — `0 sorryAx`, `0 Classical.choice`; axioms `[propext, Quot.sound]` |
| Is it already subsumed by another repository theorem? | **Not established**; it is not an instance of `permutive_aux` or `light_cone` (though related to `Rule30DrivenLeft.alt_fixed` when `c ≡ true`) |
| Does it close the general periodic-center gap? | **No** |
| Does it directly handle the short-run cases? | **No** |

## What genuinely remains limited

1. **It needs a long true run.** `periodic_center_cannot_be_all_true_on_period` denies full-period
   runs, and `run_length_le_period_sub_one` (35cy) caps the rest at `P − 1`. A balanced periodic
   block is untouched — and that is the same class `no_long_black_run`, `no_black_white_run` and
   `no_white_run_11` also miss.
2. **`reach_demand_gap` blocks the Sub-25 consumer.** Reach `P − 1` never meets demand `u − 25` with
   `u ≥ 54`. That blocks *that* combination. It does **not** prove the theorem has no other
   consumer — my earlier phrasing overreached there too.

## Status for the record

- `InductionAttempt.lean` stays **red on purpose** — it is the preserved record of the failed
  attempt, and its `triangle_aux` is supplied by `triangle_aux_recovered` and `triangle_depth_general`.
- `TriangleProved.lean` and `CenterWireScratch.lean` hold the completed proofs (`0 sorryAx`).
- This file supersedes `TRIANGLE_AUX_FIVE_QUESTIONS.md` Q3, Q1's "no new content", and Q2's
  "seed-sensitivity requires two orbits". The README's §4 and T3 must be read through this
  correction.
