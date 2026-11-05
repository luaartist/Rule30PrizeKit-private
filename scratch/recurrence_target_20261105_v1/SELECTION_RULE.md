# Frontier selection: the successor theorem, proved

**This supersedes §4–§5 of `NONTERMINAL_CLOSURE.md`.** My claim there — "unbounded footprint ⇒ no
finite case split can prove the successor theorem" — is **withdrawn**. It conflated two different
objects. Probes: `select_output_v4.py`, `FrontierSelection.lean` (compiled, Lean 4.35.0, `EXIT=0`).

## 1. The error

`frontier_footprint.py` measured the footprint of `φ_k`, which governs **how hard `D` is to compute**.
It says nothing about **how hard `D` is to prove safe**. The safety proof is a 3-bit case split on
`(B, C, D, E)` — a fixed finite object, independent of the prefix length. A growing footprint for the
*computation* is entirely compatible with a constant-size proof of *correctness*. I measured the wrong
thing and drew a hardness conclusion from it.

This is the sixth instance of the session's recurring failure mode: **null measurement → claimed
barrier.** A measurement about one object was used to assert an impossibility about another.

## 2. The rule

For a surviving prefix of `n` free bits, `r` is determined on `[0, 2n-1]`. Appending `x_n` determines
`r[2n]` and `r[2n+1]`, and exactly two new windows can appear:

    A = r[2n-2],  B = r[2n-1],  C = r[2n],  D = r[2n+1]        ABC = (A,B,C),  BCD = (B,C,D)

`C` does **not** depend on `x_n` (since `d(2n) = 1` constantly), and `r[2n+1] = x_n ⊕ φ_{2n+1}` with
`φ_{2n+1}` determined by the prefix. So **`D` is freely selectable**: take `x_n := D ⊕ φ_{2n+1}`.

    choose  D := (¬B) ∧ C

No bounded-memory assumption — `φ_{2n+1}` may be arbitrarily complicated to compute. Only the
*safety* of the result needs to be simple, and it is:

> `BCD ≠ 010`, and `CDE ≠ 010` **for every `E`**.

One choice protects two consecutive windows, and the second window's third bit `E` is not known when
the choice is made. That is what carries the induction.

**Proof (all cases).** If `B=0, C=1` then `D=1`, so `BCD = 011` and `CDE` begins `11`. Otherwise
`(B,C) ≠ (0,1)`, so `D=0`; then `BCD ≠ 010` because that would need `(B,C)=(0,1)`, and `CDE ≠ 010`
because its middle bit is `0`. ∎

## 3. Compilation

`FrontierSelection.lean`, compiled under the pinned toolchain (`lean-toolchain` = `v4.35.0`,
`lake env lean`, **EXIT=0**, no diagnostics):

```lean
theorem choose_output_avoids_two_windows (b c e : Bool) :
    ¬ (b = false ∧ c = true ∧ ((!b) && c) = false) ∧
    ¬ (c = false ∧ ((!b) && c) = true ∧ e = false) := by
  cases b <;> cases c <;> cases e <;> decide
```

plus `selected_never_centre` and `rule_closes_both_sides`. All three print their statements from
`#check`, so they are real declarations, not `sorry`.

## 4. Numerical confirmation of the iteration

`select_output_v4.py`, seeds = the 21 nonterminal nodes at depth 8, 60 further steps each:

| strategy | seeds surviving 60 levels |
|---|---|
| **selection rule `D = (¬B) ∧ C`** | **21 / 21** |
| fixed bit `0` | 0 / 21 — dies at length 9 |
| fixed bit `1` | 0 / 21 — dies at length 16 |

Precondition `(A,B,C) ≠ 010` among nonterminal seeds: **0 violations / 21** — so the `ABC` window is
already safe, exactly as the argument needs (it is child-independent, and `c>0` forces it).

Independent fresh re-check: seed `01000000` extended to 68 bits, full re-scan finds no `010`.

The contrast is the point. Fixed bits are what failed in `block_substitution.py`; the selection rule
succeeds on **every** seed, because it reads the frontier rather than ignoring it.

## 5. Consequence — CONDITIONAL, not established

**Correction.** An earlier version of this section said "this refutes universal rigidity-only
recurrence". That is **not** established and the statement is withdrawn. What is compiled is a
Boolean theorem. `FrontierSelection.lean` does **not** import `reconLeft`, does not define the
avoidance tree, and does not construct an infinite path. The 21 successful runs are regression tests
of the *construction's plausibility*, not an all-length proof.

| step | status |
|---|---|
| `D = (¬B) ∧ C` protects `BCD` and `CDE` for arbitrary `E` | **compiled Boolean theorem** |
| realising that `D` by choosing the next boundary bit | **open** — needs the general reconstruction lemma |
| the selected prefix is still nonterminal | **open** — needs dependency and window bookkeeping |
| infinite avoiding boundary exists | **construction proposed, not formalised** |
| refutes universal rigidity-only recurrence | **follows only once the above are established** |
| recurrence for the actual survivor | **open** |

So the target is: *if* steps 1–3 are formalised, *then* an infinite avoiding path in the rigidity-only
class exists, and *then* universal rigidity-only recurrence is refuted. Nothing past the first row is
yet a theorem.

**On scope — the accurate distinction.** An infinite avoiding path would belong to the rigidity-only
class. The actual survivor boundary belongs to that class too; what is unknown is whether it follows
an avoiding path. So:

> we can potentially construct an avoiding member of the larger class, but that member has not been
> identified with the actual survivor.

The equation `x_s = ¬u_empty(s)` already *is* the identification of the actual driver. The remaining
task is to exploit properties of that specific sequence, not to restate the equation.

## 5a. Alignment with the real `reconLeft` — checked

`recon_align.py` transcribes `CorePredicates.reconLeft` faithfully and compares it with the `go` used
by every probe in this directory:

| alignment | mismatches over 64 boundaries × k = 0..10 |
|---|---|
| `a = x` | 452 |
| **`a = ¬x`** | **0** |

So `go(k,t) = reconLeft a k t` with `a(j) = ¬x(j)`, which is exactly the session's bridge notation
`x_s = ¬v_s`. Two caveats recorded rather than glossed:

- the depth-0 base cases genuinely differ — `reconLeft a 0 r = decide (r % 2 = 0)` is true on even
  rows, while `go(0,t)` is constant false — but this never reaches `k ≥ 1` (rows `t = 1..4`, all
  `k ≥ 1`, agree exactly).
- `reconLeft_cone_locality` gives `reconLeft a d r` reads only `a i` with `2i + 2 ≤ d + r`, i.e.
  `i ≤ (r-1)/2` at `r = 1`, so a prefix of `n` free bits determines `r` on `[0, 2n-1]` — matching the
  bound the probes use.

```
Nonterminal(p)  ⟹  ∃ b, Nonterminal(p·b)
```

by iterating §2, hence an infinite `010`-avoiding path in the rigidity-only class by dependent choice
(finite branching, so König also applies). This is the **extension certificate**, obtained without any
finite-state quotient and without Myhill–Nerode.

**Scope, unchanged:** this refutes universal rigidity-only recurrence. It does **not** establish
avoidance for `x_s = ¬u_empty(s)`, and it does **not** refute `CQ01Empty`. The bridge is still the
whole of the remaining problem.

## 6. What is still to formalise

1. **Newest-bit selectability**: for arbitrary prefix length, `r[2n+1] = x_n ⊕ φ_{2n+1}` and every `D`
   is attained — i.e. `φ_{2n+1}` does not depend on `x_n`. (Measured `ownBit=False` for all odd `k`
   in Wolfram, `wl_C.log`; not yet a Lean theorem.)
2. **Determined-cell bounds**: exactly which `r`-indices are fixed by a prefix of length `n`, and that
   appending `x_n` adds exactly `r[2n]`, `r[2n+1]` and exactly the two windows `ABC`, `BCD`.
3. **Composition** into `Nonterminal p → ∃ b, Nonterminal (p ++ [b])` with the offset convention
   (windows are scanned from index `W+1`, so the triple at index `0` is not checked — the formal
   statement must carry that).

Status: **§2 proved** (case split, and compiled). **§4 measured.** **§6 open.**

## 7. Two bug records from this file's lineage

- `select_output.py` (v1) seeded the path with `x = [0,0,0,…]`. That prefix already contains `010` at
  offset 1, so it was never in `T_W` and the rule's precondition never held. It reported
  "PATH DIES", which was meaningless — the test never started from a legal state.
- v2 recomputed `r` from scratch each step *and* called `survives()` (recomputing it again): timed
  out. v4 computes one `r_prefix` per step, noting that after choosing `x_n` the only changed index is
  `2n+1`.
