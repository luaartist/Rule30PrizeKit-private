# Three corrections, and the object they rescue

External review of the D1–D4 derivation. **All three corrections are right, and the first is a false statement I made.** Verified below by computation and by kernel.

---

## Bug 1 — I said Rule 30 is "left- and right-permutive". It is not. (FALSE, retracted)

Over `𝔽₂`: `a(t+1,c) = a(t,c-1) ⊕ a(t,c) ⊕ a(t,c+1) ⊕ a(t,c)·a(t,c+1)`. Partial derivatives:

| w.r.t. | value | meaning |
|---|---|---|
| `a(t,c-1)` (left) | `1` | bijective — exactly **one** solution. **This is the `≤1` saturation.** |
| `a(t,c+1)` (right) | `1 ⊕ a(t,c)` | **vanishes when `a(t,c) = 1`** — right is **not** permutive |

Computed on the calibrated grid:

```
c=0 : r=0 -> 0 ,  r=1 -> 1     (differs  => permutive here)
c=1 : r=0 -> 0 ,  r=1 -> 0     (same     => NOT permutive)
```

Bi-permutivity holds only for the affine rules (90, 150, 105, 165). Rule 30 is **left-permutive only**.

What I wrote — "`cell t (−1) = ¬cell (t+1) 0`, and symmetrically on the right" — confuses a *forward* identity with an *inverse*. `cell t k = ¬cell (t+1) (k+1)` holds when `cell t k = true`; it does not let you solve for `cell (t+1) (k+1)`, and at the cone edge it is the hard-coded exterior zero, not permutivity, doing the work.

**Why it matters:** the `≤1` wall is a *leftward* fact. Every file in the repository eliminates leftward, so every file saturates at 1. The rightward direction is where `0` and `2` can appear — and nothing in the repo has gone that way.

## Bug 2 — the Hadamard square is the identity over `𝔽₂`

`a² = a` for `a ∈ 𝔽₂`, so `F ⊙ F = F` is trivial, and the ordinary series square is Frobenius `F² = F(X², Y²)`. My D2 wrote the nonlinearity as `F ⊙ F` — content-free.

The actual nonlinear term is the **shifted Hadamard correlation** with the spatial translate:

```
F ⊕ 1 = X(Y + 1 + Y⁻¹)·F  ⊕  X·( F ⊙ (Y⁻¹F) )
```

The obstruction is not self-squaring; it is that **the time variable `X` couples `F` to its own spatial correlation**, mixing adjacent sub-diagonals at every step.

## Bug 3 — the `ker₂` probe has the logic inverted, and could not have worked anyway

Hierarchy: `eventually periodic ⊊ 2-automatic ⊊ transcendental`.

- `c` eventually periodic ⟹ `C(X) = Q/(1+X^P)` rational ⟹ algebraic ⟹ 2-automatic ⟹ `ker₂` **finite**.
- Therefore **`|ker₂(c)| = ∞` would *prove* `c` is not eventually periodic** — i.e. solve Problem 1.

I wrote that unboundedness would show "the Christol/Cobham family is refuted and D4 closes like the other four." **Backwards.** Unbounded is the *goal*. And Cobham argues *toward* eventual periodicity — the opposite of what we want.

The finite test could not have distinguished anything either: on `2^10` bits, decimation `t ↦ 2^k t + r` gives `2^k` slices, all distinct for `k ≤ 5` whether the sequence is random *or* periodic with `P = 2000`; for `k ≥ 6` collisions are forced by pigeonhole. It would have shown only `T + P > 32`.

**Probe cancelled.** It was a mirage and I would have reported its output as a finding.

---

## What the corrections rescue — the rightward singular transfer

**Column-to-column, rightward.** Reading the rule at position `c+1`:

```
a(t+1, c+1) = a(t,c) ⊕ ( a(t,c+1) || a(t,c+2) )
```

- **`a(t,c+1) = false`** ⟹ `a(t,c+2) = a(t+1,c+1) ⊕ a(t,c)` — a **determination**.
- **`a(t,c+1) = true`** ⟹ the OR saturates, `a(t,c+2)` is **annihilated** (free), and a rigid **constraint** is imposed instead: `a(t+1,c+1) = ¬a(t,c)`.

So the rightward transfer is **not a function**. Per period of length `P` with Hamming weight `w` it has **`w` free coordinates and `w` constraints**; the image is a `(P − w)`-dimensional affine subspace, with **0** survivors off it and **`2^w`** on it.

**That is the arithmetic the `≤1` machinery could never produce.** Leftward: always exactly 1. Rightward: `0` or `2^w`, governed by the *weight* of the intervening column.

### Verified in the kernel — `RightwardJacobi.lean`, all `0 axioms`

```lean
right_white_determines   (t) (hc : cell t 1 = false) : cell (t+1) 1 = xor (cell t 0) (cell t 2)
right_black_forces_next  (t) (hc : cell t 1 = true)  : cell (t+1) 1 = !(cell t 0)
right_black_annihilates  (t) (hc : cell t 1 = true)  :
    rule (cell t 0) (cell t 1) false = rule (cell t 0) (cell t 1) true      -- 2-to-1
right_black_run_step {T P t} (hcenter) (hT : T ≤ t) (hc : cell t 1 = true) :
    cell (t+1) 1 = !(cell (t+P) 0)                                          -- driver-driven
```

`right_black_run_step` is the one to look at: **a black cell in column 1 forces the next value of column 1 to be the negation of the centre's value one period later.** No pool, no `BandAgree`, no depth bound — a direct recurrence from the periodic driver into column 1, in the direction where information is *destroyed* rather than conserved.

Numeric confirmation on the calibrated grid: **0** violations of the constraint over 100 rows, and at **196** black times of the intervening column the "next column" value was genuinely free.

### Relation to the existing exclusions

This is the mechanism behind `Rule30BlackRuns.nine_black`: a black cell nullifies the column to its right and imposes `a(t+1, m+1) = ¬a(t, m)`. The existing theorems exploit *long runs*; the rank view says every single black cell costs one degree of freedom, so the operative statistic is the **weight `w`**, not the **maximum run length**. That is a different statistic from every exclusion in the package — and it is the statistic the balanced case (which all existing theorems miss) is naturally expressed in.

## Corrected status of the earlier claims

| claim | status |
|---|---|
| "Rule 30 is left- and right-permutive" | **FALSE**, retracted, corrected above |
| "nonlinearity is `F ⊙ F`" | **wrong**, it is `F ⊙ (Y⁻¹F)` |
| "`ker₂` unbounded ⟹ D4 closed" | **inverted**; unbounded ⟹ Problem 1 solved; probe cancelled |
| "`≤1` fixed point, five mechanisms" | **stands**, and now has a *cause*: leftward Jacobian `≡ 1` |
| "D1 order-lifting" | **stands**, sharpened: order 2 must come from the *rightward* singular map |
| the rightward constraint lemmas | **proved**, `0 axioms` |

## The next target, correctly aimed

Not a kernel measurement. The statement to aim at:

> For a `P`-periodic centre with period-block weight `w`, the rightward transfer relation between consecutive columns has corank `w`; a configuration realises a periodic centre only if the `w` constraints are simultaneously satisfiable. Exhibit a `P`-and-weight-`w` block for which they are not.

That is a statement about **satisfiability of `w` constraints** — not about counting survivors, not a restatement, and not leftward. It is the first formulation in this arc that survives all three of those tests.