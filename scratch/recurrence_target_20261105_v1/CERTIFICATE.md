# Frontier selection certificate — COMPLETE

`FrontierSelectability.lean` (+ `FrontierSelection.lean` for the Boolean lemma).
Compiled under Lean 4.35.0 (`lean-toolchain` pinned, `lake env lean`). Every declaration audited with
`#print axioms`: **[propext, Quot.sound]**, no `sorryAx`, no `Classical.choice`.

## 1. The chain

```
explicit output selection  →  safe extension  →  compatible stages
                           →  stable limit     →  avoidance at every offset
```

| declaration | content |
|---|---|
| `recon_locality` | `recon a k t` reads only boundary bits `t … t+k-1` |
| `recon_newest_cancel` | depth `n+1` shifts by exactly the newest boundary bit |
| `odd_index_div_lt`, `boundaryOfFree_eq_upto` | the isolated arithmetic; division never enters the induction |
| `recon_free_preserved` (L1) | a prefix of `n` bits fixes every depth `k ≤ 2n` at time 1 |
| `recon_free_cancel` (L2) | only free bit `n` moves depth `2n+1`, by exactly `x n ⊕ y n` |
| `selectOutput`, `selectOutput_spec` | realise any target output; preserves depths `≤ 2n` |
| `output_rule_avoids` | `D = (¬B) ∧ C` protects `(B,C,D)` **and** `(C,D,E)` for every `E` |
| `Safe`, `safe_iff_no_occurs` | `Safe n x ↔ ∀ K, K+3 ≤ 2n → ¬ Occurs010 (boundaryOfFree x) K` |
| `safe_one` | `Safe 1` is vacuous — no seed search needed |
| `step`, `safe_step`, `safe_extend` | canonical extension preserves `Safe` |
| `stages`, `stages_safe` | every stage is `Safe` |
| `stages_stable`, `limitFree`, `limitFree_agrees` | coordinate `i` fixed from stage `i`; stable diagonal |
| `limitFree_avoids` | `∀ K, ¬ Occurs010 (boundaryOfFree (limitFree seed)) K` |
| `rigidity_only_avoiding_boundary` | `∃ x, ∀ K, ¬ Occurs010 (boundaryOfFree x) K` |
| **`not_universal_rigidity_recurrence`** | `¬ ∀ x, ∀ W, ∃ K, W ≤ K ∧ Occurs010 (boundaryOfFree x) K` |

## 2. What is established

The even-black boundary condition plus the reconstruction recurrence **do not force unbounded
depthwise `010`**. There is an explicit free-bit sequence whose reconstruction column at time 1
contains no `010` at any depth.

This is a constructed avoiding boundary and a kernel-checked theorem — not a finite-search plateau
read as one. The 21/21 greedy runs and the 68-bit extension earlier in the session were evidence for
the construction; they are not the proof.

## 3. What is NOT established

- **Not** finite support of the reconstructed initial row. Absence of this sufficient
  black-cell-forcing pattern is not absence of black cells.
- **Not** anything about `u_empty`. The constructed witness is *a* member of the rigidity-only class;
  nothing identifies it with the actual survivor. `x_s = ¬u_empty(s)` already *is* the identification
  of the actual driver, and exploiting that sequence is untouched.
- **Not** `CQ01Empty`, and `CQ01Empty` is itself a milestone, not the center-column problem.
- **Not** that reconstruction algebra, driver-sensitive tree arguments, or a different invariant are
  dead ends. Those remain open. An earlier framing that over-reached on this point is withdrawn:
  what the certificate excludes is the route that used **only** the rigid skeleton.

## 4. The earned boundary

This is separation, not a wall from the calculation: a proof route relying only on `d(even) = true`
plus the recursion is genuinely excluded for `Unbounded010`; routes that use further facts about the
actual sequence remain available.

## 5. Next diagnostic — narrow interpretation required

Let `v_avoid(s) = ¬ limitFree seed s`. Test its gap behaviour against the driver's eventual 3-or-5 gap
law. Interpretation rules, fixed in advance:

- a certified violation shows only that **this particular witness** fails that stronger constraint;
- finite agreement does not establish permanent agreement;
- even an avoiding sequence *satisfying* the gap law would challenge the sufficiency of that law for
  *this* mechanism — it would not settle `CQ01Empty`.

## 6. Housekeeping

- `output_rule_avoids` duplicates `FrontierSelection.choose_output_avoids_two_windows`; it exists
  because that file is outside this one's import graph. De-duplicate if the two are ever imported
  together.
- The file now exceeds the 30 s harness ceiling for `lake env lean`. Workaround used: `Start-Process`
  detached with redirected output, then poll. A `lake build` of `Rule30ZeroBoundary` to cache its
  `.olean`, or splitting this file, would make further work less fragile.
- `cancel_check.wls` deleted; `xor_step` / `xor_left_cancel` cover its ground with `decide`.

**Branch frozen.** Further tree statistics are unnecessary for this result.
