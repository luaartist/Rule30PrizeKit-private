# TREE_AS_PROCESS.md: what survives, what does not

**STATUS: APPLIED.** The patch this review called for has been made in place in
`TREE_AS_PROCESS.md` — `§2` corrected (`C_2 = 6` / `L_2 = 14`, mixed relations separated), `§3`
withdrawn in full, `§4` added (congruence refutation with witnesses), `§5` replaced. `§1` kept with
the König-conditional qualifier added. Recomputed independently before committing:
`quotient_test_v2.py` exits 0 in ~2.3 s and reproduces every number below, including the 1138
parent/child pairs and the `a=1 ⟹ b=2` / `a=2 ⟹ b≥1` exclusions. The commit message of `009e5ec`
still carries the two withdrawn claims; it was left unrewritten deliberately (retractions recorded,
not erased).

One sharpening of this review on re-check: `L_2` is at its ceiling of 14 at **six of seven** depths,
not all seven — `n = 12` yields 13 (that level has only 117 nodes). "Saturated" is right; "identical
at every depth" would be slightly too strong, and the patched `TREE_AS_PROCESS.md` states it as
14-of-14 with the `n = 12` exception named.

Review of `quotient_test.py` at `009e5ec`, with a repaired probe `quotient_test_v2.py`
(same directory, run with `python quotient_test_v2.py`, ~2.3 s).

The tree framing is right and should be kept. The *measurement* underneath the conclusions
is not, and two of the three interpretations built on it do not hold. Concretely: one of
your claims is **stronger** than I gave you credit for, one is **measure-dependent**, and
one should be **withdrawn**.

---

## 1. The tree framing: agreed, no change needed

`p ↦ p.b`, two children, prefix-closed; König needs finite branching plus infinitely many
nodes, not a finite state space; the obstruction to transferring `T_W` to `v = u empty` is
scope. All correct. Two sharpenings only:

- Prefix-closure is the **tree/Markov property** (the future depends only on the node).
  A Markov *chain* additionally needs a transition law; you get one by assigning
  probabilities to legal children. The deterministic labelled system is what matters here,
  and it exists. State it as: `T_W` is a deterministic rooted transition system; a
  probability law is optional decoration.
- König applies **conditionally**: it needs `T_W` to be infinite. Level sizes
  `49, …, 1650` at `n = 10..18` with ratio `1.50–1.59` per level make that overwhelmingly
  likely but do not prove it. "König applies" should read "König applies once `T_W` is
  proved infinite"; the exponential law is the missing lemma.

---

## 2. The `h ≥ 2` signature is a descendant count, not a continuation class

`quotient_test.py:101`

```python
vec = tuple(len({q for q in levels[m] if q[:n] == p}) for m in range(n+1, n+h+1))
```

That is `(#descendants at n+1, …, #descendants at n+h)`. It does not record **which**
continuations are legal. Two height-2 trees

    A = {0, 1, 00, 10}        B = {0, 1, 00, 01}

both have signature `(2,2)`, but `10` is legal only in `A` and `01` only in `B`. Equal
counts, different futures.

The table in `TREE_AS_PROCESS.md` §2 also mixes two different relations: the `h = 1` row
uses *allowed labels* (max 4), the `h ≥ 2` rows use *counts* (max 3 coordinates). Confirmed
by running both:

| measure | h = 1 |
|---|---|
| count vector `C_1` | **3** classes `(0,) (1,) (2,)` |
| labelled language `L_1` | **4** classes, identical set at every depth |

So the rows are not successive refinements of one equivalence. The `h = 1 → 4` line is
correct about `L`, and the `h = 2 → 6` line is about `C`. They are not comparable.


---

## 3. Where you are right and I was too harsh: 6 is not a census of 9

I implied "6" might be nothing but the size of a small feasible box. That was wrong, and
the repaired probe shows why. Counting feasible count vectors by dynamic programming over
the coordinate constraint (`0 ≤ coord ≤ 2`, `next ≤ 2·prev`):

| H | feasible `C_H` vectors | observed | verdict |
|---|---|---|---|
| 1 | 3 | 3 | saturated, no constraint |
| 2 | **9** | **6** | **3 vectors are structurally excluded** |
| 3 | 35 | 21 | 14 excluded |
| 4 | 201 | 91 | 110 excluded |

So `h = 2` is a real constraint, exactly as you said — and stronger than "constant at every
depth": the *same six* vectors occur at every depth `10..16`,

    (0,0)  (1,2)  (2,1)  (2,2)  (2,3)  (2,4)          absent: (1,0) (1,1) (2,0)

Two of the three exclusions are candidate laws worth trying to prove:

- `(1,0)` and `(1,1)` absent ⟹ **if a surviving prefix has exactly one surviving child,
  that child has exactly two surviving children.** Measured on every node at depths
  10–16, no exception.
- `(2,0)` absent ⟹ if both children survive, there is at least one surviving grandchild.

At `H = 3` the constraint continues in the same style, and one branch is pinned exactly
(verified over depths 10–15; the third coordinate is bounded by `2 × second`, tightly):

| `C_2` class | admitted third coordinates | |
|---|---|---|
| `(1,2)` | 1, 2, 3, 4 | |
| `(2,1)` | **2 only** | `C_2` pins `C_3` |
| `(2,2)` | 1, 2, 3, 4 | |
| `(2,3)` | 3, 4, 5, 6 | |
| `(2,4)` | 2, …, 8 | |

`(2,1) → 2` is the single most restrictive local fact produced so far: two surviving
children and one grandchild forces exactly two great-grandchildren.

That is a genuine, tabulatable, depth-stable object. It is not what I wrote it off as.

---

## 4. But it is not the object a quotient needs, and this is now proved, not argued

`6` classes at `h = 2` is true for **counts**. For the labelled continuation language
`L_H(p) = { w : |w| ≤ H, pw survives }` the numbers differ:

| H | `L_H` classes per depth (10→) | same class set at all depths? | saturation |
|---|---|---|---|
| 1 | 4, 4, 4, 4, 4, 4, 4, 4 | yes | 4 of 4 |
| **2** | **14, 14, 13, 14, 14, 14, 14** | no (13 vs 14) | 14 of 14 |
| 3 | 33, 44, 57, 80, 99, 120 | no | 120 of 169 |
| 4 | 39, 59, 91, 140, 204 | no | 204 of 472 |

The recursive subtree shape `R_H` — the actual bisimulation-style invariant, child labels
preserved — gives **numerically identical counts** at every `H` tested. Nothing is lost by
using the flat word language here; the two agree up to `H = 4`.

Reading:

- `L_1 = 4` at every depth with an identical class set: saturated, no information. Your
  reading of the `h = 1` row was right.
- `L_2 = 14` and saturated (`13` once at `n = 12`). **The two-step quotient is 14 classes,
  not 6.** Six is the count-vector shadow of fourteen.
- `L_3` climbs `33 → 120` and has not stabilised (120 of a 169-class union).

And the ceiling that forbids extrapolation: the number of possible `L_H` sets is at most
`2^(2+4+…+2^H)` — that is `4`, `64`, `16384`, `2^30`. Each is finite, for every tree.
Growth from 33 to 120 is therefore **not** evidence of unbounded information, and neither is
`29 → 73` at `h = 4`. §2's "there is no fixed finite quotient … measured, not assumed" does

---

## 5. The decisive test: congruence fails at every horizon, with witnesses

A finite transition quotient needs

    q(p) = q(p')  ⟹  [ p.b survives ⟺ p'.b survives ]  and  q(p.b) = q(p'.b),  b = 0, 1

`quotient_test_v2.py` §D tests this directly instead of assuming it. At `n = 14`:

| key | classes | members in a multi-member class | violations |
|---|---|---|---|
| `C_2` (the old measure) | 6 | 6 | **10** |
| `L_1` | 4 | 4 | 2 |
| `L_2` | 14 | 14 | **10** |
| `L_3` | 99 | 62 | 73 |
| `R_1` | 4 | 4 | 2 |
| `R_2` | 14 | 14 | 10 |

Summed over every tested depth: `L_1: 14`, `L_2: 58`, `L_3: 158`, `R_2: 58`.

The `C_2` witness, printed by the script:

    p  = 01000000101100      p' = 01000000110001      both C_2 = (1,2)
    p.0  -> BLOCKED
    p'.0 -> survives

Two prefixes with identical two-step descendant counts, disagreeing on whether appending
`0` is legal at all. So the six classes are **not** a transition system — and that is now a
witness, not an opinion. This is exactly the failure mode that a count-based signature is
built to have: a count cannot see a label.

Note also that refining the horizon makes congruence **worse**, not better
(`L_1: 14 → L_2: 58 → L_3: 158` violations). Refinement is not converging toward a
quotient on the tested range.

---

## 6. One compatibility that is true — and why it cannot be the explanation you wanted

There *is* an exact compatibility statement, and the probe verifies it on 1138
parent/child pairs:

    R_H(p) = ( R_{H-1}(p.0) if p.0 alive else None ,
               R_{H-1}(p.1) if p.1 alive else None )

so `R_H(p)` **determines** the child's `R_{H-1}(p.b)`. No information is lost — but the
horizon **drops by one per transition**. A horizon that drops cannot be iterated at fixed
horizon. That is precisely the "the transform cannot be squared" shape you are describing,
and it is real.

It is also, unfortunately, **true by definition of `R_H`**, for any tree whatsoever,
including a perfectly finite-state one. So it cannot carry the weight of a discovery, and
it cannot explain a specific upstream theorem. It is the right *vocabulary*; it is not a
*result*.

---

## 7. Three claims to withdraw or restate

**(a) "The boundary is sharp: 2 levels summarised, 3 or more not."** Withdraw.
`L_2 = 14` classes and is saturated, so the *shape* of the claim survives at `h = 2`
("depth-stable and saturated") while the number does not (14, not 6). `L_3` and `L_4`
growing is consistent with a fixed finite set that has not been saturated by depth 15 —
`120` of `169` and `204` of `472` show the union is still expanding as deeper levels are
admitted, which is a sampling effect until the ceiling `16384` / `2^30` is approached.
No sharp boundary has been established.

**(b) "This is a contracting reservoir valid for a bounded horizon, matching
`p = 33/40 < 1`."** Withdraw. In `Rule30FadedMemoryReservoir.lean:34,182` the pole is
`8250/10000 = 33/40` and the claim there is a *bounded trajectory* of a specific scaled
linear system. Geometric decay with `p < 1` gives `p^h > 0` at **every** finite `h` — it
does not a produce a cutoff at any particular `h`, and it certainly does not single out
`h = 2`. There is no map between a 14-class continuation language and a `33/40` pole.
The analogy is unearned.

**(c) "`u_empty_transform_not_spaced` is explained by 2-step quotients not composing."**
Withdraw. Two separate problems:

- *Factually*, the upstream theorem has its own proof: under the assumption that the
  transformed gate is spaced, `transform_spaced_iff` forces certain original gate bits
  white while `u_empty_black_within` supplies a contradicting black bit. It does not
  invoke a tree signature or a composition obstruction.
- *Mathematically*, "finite quotients do not compose" is false as stated. Genuine transition
  quotients (congruences) compose under iteration by construction. What fails to compose is
  a **truncated observation that was never a congruence** — which is a property to test per
  candidate, and which `§5` tests, and which fails. Replacing "finite quotients do not
  compose" by "this truncated observation is not a congruence" makes the sentence true and
  removes the explanation of the upstream theorem with it.

---

## 8. What is left, and the one test that would actually settle something

**Survives:** the tree framing (§1), the depth-stable six-vector constraint on `C_2` with
its two candidate laws (§3), the measured `L_2 = 14` saturated quotient, and the
horizon-decreasing compatibility as vocabulary (§6).

**Unchanged:** `RecurrenceObligation` is open. Nothing here is evidence about whether `T_0`
is finite or infinite, and no finite quotient has been shown to exist or to be impossible.

The decisive object is not a class count. It is the **Myhill–Nerode style invariant**:

    p ~ p'  ⟺  p and p' have the same residual subtree (full, unbounded height)

`T_W` is finite-state iff `~` has finitely many classes. No truncation can decide it, because
every truncation is finite for every tree. What a truncation *can* do is refute candidates,
and `§5` does exactly that, with witnesses, at `H = 1, 2, 3`.

Two things that would move this:

1. **Prove the two §3 laws** (`a = 1 ⟹ b = 2`; `a = 2 ⟹ b ≥ 1`) from the recurrence.
   They are local, testable, and if they hold they constrain the transition structure in a
   way that a count alone cannot. This is cheap and real.
2. **Stop trying to quotient and use König properly.** `T_W` infinite (level growth `~1.55^n`,
   needs proof) + finite branching gives an infinite path in the rigidity class
   immediately. That path is not `u empty` — which is your scope objection and it is the
   honest obstruction. The work is entirely in the bridge `x_s = ¬v_s` for `v = u empty`,
   not in the state size.

**Status labels:** §1 proved/standard. §3 measured (depths 10–16), laws open.
§4 measured. §5 measured-refutation, complete. §6 proved, trivial. §7 withdrawals.
§8 open.

not follow from a count that is bounded above a priori.
