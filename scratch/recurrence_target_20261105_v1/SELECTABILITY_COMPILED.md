# Selectability compiled: locality + newest-bit cancellation

`FrontierSelectability.lean`, compiled under the pinned toolchain (`lean-toolchain` = `v4.35.0`,
`lake env lean`, **EXIT=0**). Axioms for both theorems: **`[propext, Quot.sound]` — no `sorryAx`.**

These are statements about the **real** `Ruliology.CellularAutomata.Rule30ZeroBoundary.recon`
(`lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean:507`), imported rather than mirrored.

## 1. What compiled

```lean
theorem recon_locality (a b : Nat → Bool) :
    ∀ (k t : Nat), (∀ i, i < k → a (t + i) = b (t + i)) → recon a k t = recon b k t

theorem recon_newest_cancel (a b : Nat → Bool) :
    ∀ (n t : Nat), (∀ i, i < n → a (t + i) = b (t + i)) →
      (recon a (n + 1) t ^^ a (t + n)) = (recon b (n + 1) t ^^ b (t + n))
```

Both subtraction-free, indexed exactly as specified: cancellation is at reconstruction depth `n+1`,
newest boundary bit `t+n`, and `n = 0` is `a t ⊕ a t = b t ⊕ b t`.

**Proof structure, as recommended:** locality first, then cancellation by an **ordinary** induction on
`n`. A two-step induction is not needed once locality is available. In the step, the two `||` terms
are never simplified — they are only shown **equal** by `recon_locality`, which is the whole point of
proving it separately. The single Boolean step is isolated as `xor_step` and closed by `decide` over
all assignments.

## 2. Two Lean errors worth recording

- **`sorryAx` silent admit.** My first version type-checked *and printed both theorems from `#check`*
  while reporting `LEAN_EXIT=1`. `#print axioms` then revealed `[propext, sorryAx, Quot.sound]` — the
  declarations existed but were **admitted**. Printing a statement is not evidence of a proof; only
  `#print axioms` is. Any file in this directory whose `#check` output was read without an axioms
  check should be re-read the same way.
- **`Nat.strong_induction_on` does not exist** in this core. Replaced with an explicit two-statement
  `Nat.rec` (the `(P k) ∧ (P (k+1))` form), which also matches `recon`'s own `k+2` recursion more
  directly than strong induction would.

## 3. Status

| step | status |
|---|---|
| Boolean rule `D = (¬B) ∧ C` protects `BCD`, `CDE` | **compiled**, `FrontierSelection.lean`, no `sorryAx` |
| **locality** | **compiled**, `recon_locality`, no `sorryAx` |
| **newest-bit cancellation** | **compiled**, `recon_newest_cancel`, no `sorryAx` |
| L1 / L2 as `boundaryOfFree` specializations | **next** — needs the `Nat` division bound (`1+i` odd ⇒ `(1+i)/2 ≤ n-1`) |
| selection realises `D*`, preserves earlier depths | measured (n ≤ 5); Lean open |
| extension / nonterminality preservation | open |
| infinite avoiding path | open |
| refuting universal rigidity-only recurrence | **open** |

## 4. Note on L1 / L2 derivation

`L1` is `recon_locality` at `k`, `t = 1` with `boundaryOfFree` agreement on boundary indices
`1 … k`. For `k ≤ 2n` every odd index `1+i ≤ 2n-1` has free-bit index `(1+i)/2 ≤ n-1 < n`, and even
indices are `true` on both sides — so the hypothesis is discharged by `∀ i < n, x i = y i`.

`L2` is `recon_newest_cancel` at `n`, `t = 1`; the newest boundary index is `2n+1`, whose value is
`x n` on one side and `y n` on the other.

The remaining work in both is the same arithmetic side-condition, and it is where `Nat` division
appears — so it must be done with care: `(1+i)/2` needs the parity case split, and `omega` alone will
not close it. This is deliberately left as the next step rather than stated prematurely.

## 5. Scope, unchanged

Nothing here constructs an infinite path or identifies one with the actual survivor. An infinite
avoiding path would be a member of the rigidity-only class; the equation `x_s = ¬u_empty(s)` already
*is* the identification of the actual driver, and exploiting that particular sequence remains the
whole of the remaining problem. `CQ01Empty` is untouched.
