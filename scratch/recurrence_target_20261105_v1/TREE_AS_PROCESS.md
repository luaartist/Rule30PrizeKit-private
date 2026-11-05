# The tree as a transition system, and how much information a node carries

**STATUS: PARTIALLY WITHDRAWN.** Patched in place after review. `§1` stands (with one condition
added). `§2` is corrected — my table mixed two different relations, and the two-step quotient is
**14**, not 6. `§3` is **withdrawn in full** (reservoir analogy and transform explanation both
unearned). `§4` is new: the six-class quotient is refuted with explicit witnesses. Full audit:
`TREE_AS_PROCESS_CORRECTION.md`; repaired probe `quotient_test_v2.py` (exit 0, ~2.3 s).

The commit message of `009e5ec` still asserts the two claims withdrawn here. It is left in place
rather than rewritten, on the same reasoning used everywhere else in this project: retractions are
recorded, not erased.

## 1. Where I was wrong

| what I said | why it was wrong |
|---|---|
| "a Markov chain needs fixed transitions; we don't have them" | The tree transition **is** fixed: `p ↦ p.b`, two children. `T_W` is a **prefix-closed deterministic labelled rooted transition system** — that is the precise description and it is all this argument needs. (Earlier wording here said "tree/Markov property"; dropped in `§5` cleanup — no probability law is involved and the word Markov adds nothing to the extension proof.) |
| "König cannot apply because the state is an unbounded prefix" | König needs **finite branching** (2, satisfied) and infinitely many nodes. It does not need a finite state space. König applies to `T_W` — **conditionally on `T_W` being proved infinite**, which is the missing lemma. Level ratios `1.50–1.59` at `n = 10..18` make that overwhelmingly likely, not proved. |
| "the footprint kills the finite-state treatment" | The footprint constrains `F 0 k` as a function of `v`. It says nothing about how much a **tree node** carries about its own extensions. Different question, and I conflated them. |

The real obstruction to transferring `T_W` to the survivor is **scope**: `T_W` ranges over the
rigidity-only class (arbitrary `x`), while the target is about the single sequence `v = u empty`. That
is a scope objection, not a finite-state one.

## 2. How much does a node carry? Measured — and my table mixed two relations

**My error, stated first.** `quotient_test.py` computed, for `h ≥ 2`,

```python
vec = tuple(len({q for q in levels[m] if q[:n] == p}) for m in range(n+1, n+h+1))
```

a **descendant count**, not the set of legal continuations. Two trees `A = {0,1,00,10}` and
`B = {0,1,00,01}` both give `(2,2)` while legalising different length-2 words. Equal counts, different
futures. So a count is not a continuation class, and my `h = 1` row (measured by *labels*) was never
comparable with my `h ≥ 2` rows (measured by *counts*).

Repaired in `quotient_test_v2.py`, three relations measured separately. Level sizes `n=10:49, 13:186,
16:696, 18:1650`.

| horizon | `C_H` count vector | `L_H` labelled continuation language | feasible `C_H` ceiling (DP) |
|---|---|---|---|
| 1 | **3**, constant `n=10..17` | **4**, *identical set* every depth | 3 |
| 2 | **6**, constant `n=10..16` | **14**, at ceiling 14 at six of seven depths (`n=12` gives 13) | 9 |
| 3 | **21**, constant `n=13..15` | 120 (union 169), still climbing | 35 |
| 4 | 91 (union), still climbing | 204 (union 472), still climbing | 201 |

`R_H` (canonical subtree shape with labels kept) returns numerically identical counts to `L_H` at every
`H` tested, so nothing is lost in the flat language.

What is real here:

- `C_1 = 3` **attains** its ceiling, so one step imposes nothing. The `4` I originally reported was
  `L_1`. My old table compared 4 against 6 and called it all one relation.
- **`C_2 = 6` out of 9 feasible is genuine structure**, and stronger than "constant": the *same six*
  vectors recur at every depth 10–16 —

      (0,0)  (1,2)  (2,1)  (2,2)  (2,3)  (2,4)          absent: (1,0) (1,1) (2,0)

  Two exclusions read as candidate laws, both open:

  - exactly one surviving child ⟹ **exactly two** surviving grandchildren (`a=1 ⟹ b=2`), no exception;
  - both children survive ⟹ **at least one** grandchild (`a=2 ⟹ b≥1`).

- **The two-step quotient is 14, not 6.** Six is the count-vector shadow of fourteen labelled classes.
- **Withdrawn: "no fixed finite quotient ⟹ unbounded information."** `L_3` climbing `33→120` is bounded
  a priori by `16384`, and `L_4` by `2^30`; growth to depth 15 is a **sampling effect**, not evidence
  of unboundedness. Whether a fixed finite quotient exists is **open** — it is neither exhibited nor
  excluded here.

## 3. The reservoir and transform connection — WITHDRAWN

Both bridges drawn here are retracted. They were the most attractive part of the previous version and
they are the part that does not hold.

**(a) "A contracting reservoir valid for a bounded horizon, matching `p = 33/40`."** Withdrawn.
In `Rule30FadedMemoryReservoir.lean` the pole is `8250/10000 = 33/40`, and the theorem there concerns a
*bounded trajectory* of a specific scaled linear system. Geometric decay with `p < 1` gives `p^h > 0` at
**every** finite `h`; it produces no cutoff at any horizon, and certainly none at `h = 2`. There is no
map from a 14-class continuation language to a `33/40` pole. The analogy was unearned.

**(b) "`u_empty_transform_not_spaced` is explained by 2-step quotients not composing."** Withdrawn, on
two independent grounds.

- *Mathematically*, "finite quotients do not compose" is **false as stated**. Genuine transition
  quotients are congruences and compose under iteration by construction. What fails to compose is a
  **truncated observation that was never a congruence** — a per-candidate property, testable in
  principle, and tested in §4 below, where it fails.
- *Factually*, the upstream theorem has its own proof: assuming the transformed gate is spaced,
  `transform_spaced_iff` forces certain original gate bits white, and `u_empty_black_within` supplies a
  contradicting black bit. It does not invoke a tree signature or any composition obstruction. Two
  unrelated arguments were made to look like one.

**Kept, with no content attached:** `R_H(p)` determines `R_{H-1}(p.b)` — verified on 1138 parent/child
pairs at depths 10–14. This is true **by definition of `R_H`, for any tree, including finite-state
ones**. It is the same fact as "the horizon drops by one per step", which is exactly why a fixed
horizon cannot be iterated. Right vocabulary, zero information.

## 4. The six-class quotient is refuted, with witnesses

The decisive test is not a class count but whether the classes respect the transition. For every pair
`p, p'` in the same class and every `b`: does `p.b` survive iff `p'.b` survives, and do the children
share a class? Measured at `n = 14`:

| relation | classes | congruence violations | witness |
|---|---|---|---|
| `C_2` (count) | 6 | **10** | `p=01000000101100`, `p'=01000000110001`, both `(1,2)`; `p.0` **blocked**, `p'.0` survives |
| `L_1` | 4 | 2 | `p=01000000101110`, `p'=01000000110000` |
| `L_2` | 14 | **10** | `p=01000000101100`, `p'=01000010101010` |
| `L_3` | 99 | **73** | `p=01000000101100`, `p'=01000010110000` |

Totals over all tested depths: `L_1: 14`, `L_2: 58`, `L_3: 158`, `R_2: 58`.

Two readings:

- **Every candidate truncation dies**, including the 14-class one, and each death comes with an explicit
  witness rather than an impression. Refuting candidates is the one thing truncations *can* do.
- **Refining makes congruence worse, not better** (`2 → 10 → 73`). So this is not a case of a summary
  too coarse to be a congruence that a finer one would repair; the failure is structural at every
  horizon tried.

## 5. What survives, and what is unchanged

**Survives:** the tree framing (§1 — fixed transition, prefix-closure, König conditional on infinitude,
obstruction is **scope** not state size); the depth-stable six-vector constraint `C_2` with its two
candidate laws (§2); the measured `L_2 = 14` continuation language (§2); and the congruence refutation
with witnesses (§4). Also kept: `x_s = ¬v_s` as the bridge target.

**Unchanged:** `RecurrenceObligation` is **open**. Nothing here is evidence about whether `T_0` is
finite or infinite, and no fixed finite quotient has been shown to exist or shown impossible.

The decisive object is not a class count — it is the **Myhill–Nerode style invariant**

    p ~ p'  ⟺  p and p' have the same residual subtree (full, unbounded height)

`T_W` is finite-state iff `~` has finitely many classes. **No truncation decides this**, because every
truncation is finite for every tree, finite-state or not. Truncations refute candidates; they do not
decide finiteness.

Two moves that would actually advance this:

1. **Prove the two §2 laws** (`a=1 ⟹ b=2`; `a=2 ⟹ b≥1`) from the recurrence. They are local and
   testable, and if they hold they constrain the transition structure in a way no count can.
2. **Use König properly and put the work in the bridge.** `T_W` infinite (needs proof) plus finite
   branching gives an infinite path in the rigidity class at once — but that path is *not* `u empty`.
   That is the scope objection, and the entire difficulty sits in the bridge `x_s = ¬v_s` for
   `v = u empty`, not in the state size.

**Caveat, unchanged in force:** no bounded-horizon observation here — of any horizon, by any of `C_H`,
`L_H`, or `R_H` — is an invariant family, a certificate, or evidence about `T_0`'s finiteness.
