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

Each suffices for `CQ01Empty` independently. Neither implies the other.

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
| **G1 gap language** | `¬u_empty` eventually 3-or-5 gapped | yes — many sequences are gapped |
| **G2 trap-path** | the trajectory passes through the specified trap states (`u_empty_146`, `u_empty_black_within`, `entry_empty`, …) | fewer |
| **G3 actual trajectory** | everything known about `u_empty` specifically | none |

`limitFree`'s witness lives in the bare skeleton class, **below** G1 — it satisfies `d(even) = true` and
nothing else. That is precisely why it is a legitimate counterexample to skeleton-only recurrence and
irrelevant to G1–G3.

## 5. The next probe, and what it can and cannot decide

**Implication investigated:** *does the gap language alone (class G1) suffice to force Target A?*

**Probe:** take `v_avoid = ¬ limitFree seed`, the everywhere-avoiding witness, and test whether it
satisfies the eventual 3-or-5 gap law.

**Information content, stated in advance — one direction only:**

| outcome | what it establishes | what it does NOT establish |
|---|---|---|
| `v_avoid` **satisfies** the gap law | the gap language is **not sufficient** to force Target A; route (a) of §6 is dead and efforts must move to G2/G3 | nothing about Target B; nothing about `u_empty` |
| `v_avoid` **violates** the gap law | only that *this witness* leaves G1 | **nothing** about whether G1 forces Target A — one violating witness is silent on sufficiency |

The asymmetry is the whole point. A violation is the null outcome and must not be written up as a
barrier. This is the session's recurring failure mode stated in advance so it cannot recur here.

**Not a probe of:** whether `u_empty` recurs (that is the target itself), nor infinite support (Target B),
nor anything at class G2 or G3.

## 6. Routes, kept distinct

For Target A: (a) the gap language alone forces it; (b) the trap trajectory or driven evolution forces
it. For Target B: the upstream `Q01Gap` route, which needs no recurrence of this particular word.

Given the §5 asymmetry, the cheapest high-value probe is the one above; but its ceiling is a
**negative** result about route (a), not progress on Target A itself. If it returns the null outcome,
the honest next step is to state which G2 hypothesis to add — not to re-run the same class.

## 7. What would change this plan

- A G1 counterexample that is avoiding **and** gap-satisfying: kills route (a) conclusively, redirects to G2.
- A proof that `¬Occurs010`-everywhere implies finite support in the constrained class: would make
  Target A and Target B equivalent and collapse the distinction — worth checking early.
- Obtaining `Rule30GateTrap` in the build: makes class G2 statable without a named hypothesis.

## 8. Scope discipline

`CQ01Empty` is a milestone, not the center-column problem. The million-bit dataset is a finite resource;
its existence supports experiments, not infinite theorems. No statement here should be phrased as
excluding a proof architecture — `finite entry + invariant closure` remains live and is the upstream
shape.
