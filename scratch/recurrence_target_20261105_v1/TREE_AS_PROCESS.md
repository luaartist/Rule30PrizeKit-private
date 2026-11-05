# The tree as a transition system, and how much information a node carries

`quotient_test.py`. This corrects three errors of mine and reports a measurement that connects to the
reservoir question and to `u_empty_transform_not_spaced`.

## 1. Where I was wrong

| what I said | why it was wrong |
|---|---|
| "a Markov chain needs fixed transitions; we don't have them" | The tree transition **is** fixed: `p ↦ p.b`, two children. Prefix-closure **is** the Markov property — a node's future depends only on the node. `T_W` is already a Markov-style transition system in tree coordinates. |
| "König cannot apply because the state is an unbounded prefix" | König needs **finite branching** (2, satisfied) and infinitely many nodes. It does not need a finite state space. König applies to `T_W`. |
| "the footprint kills the finite-state treatment" | The footprint constrains `F 0 k` as a function of `v`. It says nothing about how much a **tree node** carries about its own extensions. Different question, and I conflated them. |

The real obstruction to transferring `T_W` to the survivor is **scope**: `T_W` ranges over the
rigidity-only class (arbitrary `x`), while the target is about the single sequence `v = u empty`. That
is a scope objection, not a finite-state one.

## 2. How much does a node carry? Measured

For a surviving prefix `p` at depth `n`:

- `sig_1(p) = { b : p.b survives }` — the one-step continuation pattern
- `sig_h(p) = (#descendants at n+1, …, n+h)` — the h-step descendant-count vector

Distinct-signature counts among the survivors (level sizes: n=10:49, 13:186, 16:696, 18:1650):

| horizon | distinct classes at every depth tested |
|---|---|
| h = 1 | **exactly 4**, constant for all `n = 10..17` |
| h = 2 | **exactly 6**, constant for all `n = 10..16` |
| h = 3 | 16, 16, 20, 21, 21, 21 (`n = 10..15`) |
| h = 4 | 29, 41, 53, 65, 73 (`n = 10..14`) |

Reading:

- `h = 1` giving 4 is **not** compression — 4 is the number of subsets of `{0,1}`. Every possible
  one-step pattern occurs at every depth. So a node carries *no* one-step information constraint.
- `h = 2` giving **exactly 6 at every depth** is real structure: every node's two-step descendant
  counts fall into one of only 6 patterns, at every scale.
- `h = 3` is roughly stable near 21; `h = 4` **grows** (29 → 73) and does not look bounded.

**Conclusion: there is no fixed finite quotient.** The h-step signature count increases with `h`, so a
node carries **unbounded** information about its own far future. Not bounded-memory.

## 3. The part that connects to the reservoir and to `u_empty_transform_not_spaced`

The measurement is not uniformly negative, and the boundary is informative:

> information about the next **2** levels is finitely summarised (6 classes, constant across depth);
> information about **3 or more** levels is not.

That is exactly the shape of a **contracting reservoir valid for a bounded horizon**. A reservoir state
that loses information at rate `p < 1` reproduces the next `h` levels accurately only while the
contracted tail has not yet returned to influence the readout. Here that horizon is `h = 2`: the map
`(node) ↦ (two-step behaviour)` has 6 classes and can be tabulated, but it cannot be iterated, because
the three-step behaviour is not a function of the two-step class.

**This gives a structural explanation for the upstream warning.** `u_empty_transform_not_spaced` says
the spacing translation cannot be applied twice to the gate. The quotient measurement says why in
general terms: the transform is a 2-step finite quotient, and finite quotients of this kind do not
compose. Any iteration would need a quotient that survives one more level, and at h = 3 the class count
already leaves 6 and climbs.

This also matches the reservoir module's own numbers: `Rule30FadedMemoryReservoir` has contraction pole
`p = 33/40 < 1` and a bounded trajectory, i.e. a genuinely contracting channel — and a contracting
channel is a bounded-horizon summary by construction, not an invariant.

## 4. What this changes and what it does not

- **Changes:** the tree framing is the right one and I dismissed it wrongly. The transition system
  exists; König applies; the obstruction is scope (rigidity class vs the single `v`), not state size.
- **Does not change:** R6 (`RecurrenceObligation`) is still open. A finite quotient would have given
  pigeonhole, and there is no fixed finite quotient — measured, not assumed.
- **New, usable:** `h = 2` **is** finitely summarised with exactly 6 classes at every depth. That is a
  concrete, tabulatable object, and it is the only bounded-horizon summary available. If anything is to
  be pushed, it is the question of what extra structure bridges 6 classes at h=2 to h=3 and beyond.

**Caveat, unchanged in force:** a bounded signature count at fixed `h` is a quotient for `h` steps. It
is not an invariant family, not a certificate, and not evidence that `T_0` is finite or infinite.
