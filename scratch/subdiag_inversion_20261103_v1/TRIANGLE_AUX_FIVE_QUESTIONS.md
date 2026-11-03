# The five questions on `triangle_aux` — answered, with one correction to the earlier README

Not committed. Module untouched. This document **supersedes §4 of `README.md`**, which answered Q3
wrongly.

Object under examination (`InductionAttempt.lean`):

```lean
theorem triangle_aux : ∀ n : Nat, ∀ d : Nat, d ≤ n → ∀ s : Nat,
    (∀ i : Nat, i ≤ d → cell (s + i) 0 = true) → L d s = neg d (cell (s + d) 0)
```
with `L d t = cell t (-(d))`, `neg d` negating `d` times, and the proved step
```lean
L_step (k s) : L (k + 1) (s + 1) = xor (L (k + 2) s) (L (k + 1) s || L k s)
```

---

## Q1 — Does it impose a new relation on a reachable seed-derived state?

**Yes for each `d`, but no content beyond what is already banked.**

Given a true-run of length `d + 1` at `s`, it asserts column `−d` at time `s` is `±` the centre at
`s + d`. Genuine, and on a reachable state — the run is an honest hypothesis about the seed's
evolution.

But its content **is** the five instances already proved at `0 axioms`
(`center_true_forces_left_{two,three,four,five}`, plus `§1r` Seam A at `d = 1`). The general form
adds no relation its instances do not already exhibit. And the hypothesis is capped: a true run
cannot span a full period (`periodic_center_cannot_be_all_true_on_period`), and
`run_length_le_period_sub_one` (35cy) gives `W ≤ P − 1`.

---

## Q2 — Is it a specialization of `light_cone`, `permutive_aux`, `cell_eq_L`, or another theorem?

**No — not a specialization. But it lives in the mechanism class of `permutive_aux`, and that is the
important half of the answer.**

| theorem | compares | structure |
|---|---|---|
| `permutive_aux` (`Rule30DrivenLeft.lean:308`) | two **seeds** `s`, `s'` | *seed-sensitive*: agree on a window, differ at the edge |
| `triangle_aux` | one orbit against itself | *self-comparison*: run of trues ⟹ signed copy of the centre |

Neither implies the other. `triangle_aux` is **not** an instance of `permutive_aux`, and `cell_eq_L`
(identifying the driven half with the real half) does not give it either.

But `permutive_aux` is the **seed-sensitive** form — the object that can carry an incompatibility
between two candidate evolutions — whereas `triangle_aux` compares one orbit to itself and therefore
cannot. That asymmetry is why Q4 comes out empty.

---

## Q3 — Does its induction preserve every needed boundary condition?

**No — and the earlier README's diagnosis was wrong.** The defect is not a missing "window conjunct".
It is that **the recursion is not well-founded on depth at all**.

### Dependency direction, read off `L_step`

```
L (k+1) (s+1) = xor ( L (k+2) s ) ( L (k+1) s || L k s )
                 └── depth k+2 at time s ──┘
```

Proving the wire at depth `d`, time `s` needs the step at time `s−1`, which references depth **`d+1`**
at time `s−1`. Depth grows as time shrinks: `d → d+1 → d+2 → …`

**So a naive induction on `d` is not well-founded.** The recursion terminates at the **left
light-cone boundary**, where the column index leaves the cone and the cell is exterior (white). The
measure is *distance to the boundary*, not depth.

### Why this makes the run length the measure, not just the hypothesis

Each level demands a centre cell one step further out, and the run supplies it until exhausted. So
`W` in `W ≤ P − 1` is the induction's **termination measure**, not merely its hypothesis' size. That
is why the wire stops at the run length and cannot be extended by any finer argument.

### This is what `permutive_aux`'s window is doing

`permutive_aux` tracks `-((k + 1 - j) : Int)` — a window index shrinking by one per step, with a
flipped edge at its boundary. **That index is the distance-to-boundary measure.** The package has the
recursion structure right; `triangle_aux` omitted the index and stated the result as a flat function
of `d`, which is unprovable as stated regardless of any tactic difficulty.

### Consequence for the earlier `neg`-transparency note

That diagnosis (`CENTER_WIRE_RESULTS.md` §7) was a *secondary* obstacle on a *mis-structured*
statement. `@[irreducible] neg` would not have made this proof go through. Recorded so the earlier
entry is not treated as the whole story.

---

## Q4 — If proved, which explicit compatibility equation would it force to fail?

**None.**

`triangle_aux` needs a true run of length `d + 1`. The demand from the rigidity law is depth `u − 25`
with `u ≥ max(T, 54)`, and `reach_demand_gap` proves

```
T ≥ 54  ⟹  ¬((T + P) − 25 ≤ P − 1)
```

so reach (`P − 1`) never meets demand. A proved `triangle_aux` would force no compatibility equation
to fail, because it cannot be applied where the rigidity law bites: its only would-be consumer is a
statement about a run of length ≥ `u − 25`, and no such run exists under a periodic driver.

---

## Q5 — Does it cover an arbitrary periodic driver or only a restricted word class?

**Strictly restricted**, in two ways:

1. the hypothesis needs `d + 1` consecutive **trues**, so it applies only to drivers with a true run
   of that length;
2. by 35cy that run is capped at `P − 1`, so it cannot be pushed to a full period.

A periodic block with no long true run — the balanced case that `no_long_black_run`,
`no_black_white_run` and `no_white_run_11` also fail to exclude — is untouched.
**`triangle_aux` and the package's existing exclusions miss the same class.** That is the live gap,
and `triangle_aux` does not address it.

---

## Verdict

| Q | answer |
|---|---|
| 1 | new per `d`, but no content beyond the five banked instances; hypothesis capped at `P − 1` |
| 2 | **not** a specialization; same mechanism class as `permutive_aux`, which is seed-sensitive and therefore strictly stronger |
| 3 | **fails** — recursion not well-founded on depth; the measure is distance to the left boundary, which is what `permutive_aux`'s shrinking window encodes |
| 4 | **nothing** — `reach_demand_gap` blocks every application |
| 5 | **restricted** to drivers with a long true run; misses the balanced class, as does the existing package |

**Archive as an attempt.** No new mathematical content. Two findings worth keeping:

1. **Dependency direction.** Depth grows as time shrinks, so every leftward-wire argument terminates
   at the boundary and its bound is a run length. That is a structural reason, not a tactic failure,
   and it explains why `permutive_aux` is shaped as it is.
2. **Seed-sensitivity.** `permutive_aux` compares two orbits and can therefore carry an
   incompatibility; `triangle_aux` compares one orbit to itself and cannot. Any future argument
   aimed at Problem 1 must be seed-sensitive in this sense.

---

## Relation to the research task, stated plainly

The task is to generalise a **seed-sensitive incompatibility** beyond the already excluded driver
classes.

`triangle_aux` contributes **neither half**: it is not seed-sensitive (Q2), and it does not reach
beyond the excluded classes (Q5). That is the honest reason to archive it, and it is independent of
the induction failure in Q3 — even a proved `triangle_aux` would have been the wrong instrument.

The correct instrument is `permutive_aux`-shaped: two candidate evolutions, agreeing on a window,
differing at one edge, pushed until the centre's own periodicity supplies a second, conflicting
window. The package supplies the propagation machinery
(`light_cone`, `permutive_aux`, `permutive`, `barrier_exists`, `barrier_unique`); what it does not
supply — and what the research task actually is — is the second window.

## Status of this document

- Supersedes `README.md` §4 (which had Q3's cause wrong).
- Adds no code. No file imported, no lakefile change.
- `README.md`'s TODO (T1–T4) stands, with T3 struck: the corrected triangle is `permutive_aux`'s
  mechanism, so proving a variant of it is a re-derivation. T1 (classify all `2^P` words for
  `P = 3…8` against the existing exclusions) remains the highest-value next step.