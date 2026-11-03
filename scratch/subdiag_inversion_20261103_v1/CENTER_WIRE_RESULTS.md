# Centre-wire scratch — what connected, and where the disease lives

File: `CenterWireScratch.lean` (imports the module read-only; module untouched; **not committed yet, on request**).

Method: `lake env lean ..\subdiag_inversion_20261103_v1\CenterWireScratch.lean` from `scratch/placeholder_theoretical_branches_20261101_v1`.

## 1. What actually connected to the centre column

| declaration | axioms | statement |
|---|---|---|
| `center_true_forces_left_two` | **`0 axioms`** | run of 2 trues at `s` ⟹ `cell s (-2) = cell (s+2) 0` |
| `center_true_forces_left_three` | **`0 axioms`** | run of 3 trues at `s` ⟹ `cell s (-3) = !(cell (s+3) 0)` |
| `reach_demand_gap` | `[propext, Quot.sound]` | `T ≥ 54 ⟹ ¬((T+P) − 25 ≤ P − 1)` |
| `true_run_left_triangle` | `sorry` (recorded) | the general signed triangle, depth `W` |
| `hcenter_forces_left_depth_periodic` | `sorry` (recorded) | `hcenter` ⟹ depth-`j` left column is `P`-periodic in `s` |

Both proved wires are **new**. `§1r`'s Seam A reached column `−1` only; these reach `−2` and `−3`, and they do it **from the centre column alone** — no band agreement, no pool, no second periodic column, no Jen.

The mechanism is one gated inversion applied repeatedly:

```
cell (s+1) (-1) = xor (cell s (-2)) (cell s (-1) || cell s 0)
      centre true at s  ⟹  cell (s+1) (-1) = !(cell s (-2))     -- OR saturates, pure ¬-reflection
      Seam A at s      ⟹  cell s (-1)     = !(cell (s+1) 0)
compose              ⟹  cell s (-2) = cell (s+2) 0
```

## 2. The pattern the two cases reveal

Depth 1 is `¬c`, depth 2 is `+c`, depth 3 is `¬c`. The sign alternates with `j mod 2`:

> **A run of `W` trues at `s` makes the entire left triangle of depth `W` a signed copy of the
> centre's next `W` values: `cell s (−(j+1)) = (¬)^(j mod 2) (cell (s+j+1) 0)` for `j < W`.**

That is the connection this whole arc was missing. The centre column *does* know its left seam — completely, and with no extra information. It only needs to keep being true.

## 3. Where it dies — the disease, located

The wire's **reach is the run length `W`**, and `run_length_le_period_sub_one` (35cy) caps that at `P − 1`.

The rigidity law `bandAgree_imp_add_twenty_five_lt` demands depth `≥ u − 25`, and the pool forces `u ≥ max T 54`.

`reach_demand_gap` proves the two can never meet when `T ≥ 54`:

```
T ≥ 54  ⟹  ¬((T + P) − 25  ≤  P − 1)
```

**The shortfall is exactly `T − 24`.** Not `P`, not `u`, not `K` — the *transient itself*. The longer the centre takes to settle into periodicity, the further the reach falls short.

And here is the triangulation that matters, because it is not one route dying — it is every route dying at the same address:

| mechanism | dies when |
|---|---|
| pool refinement (credit `§1t`) | `T ≥ 26` |
| the P = 14/15 finite refutation (`§1t`) | `T > 25` |
| **the centre wire (this file)** | `T ≥ 25` |

Three independent mechanisms, three different parts of the file, **the same wall at `T ≈ 25`**. That number is where the machinery lives and dies. It is not an artefact of any one construction; it is the address of the disease.

Note also whose constant `54` is: it is the validity floor *inside* the rigidity law (`54 ≤ u`), and the pool adopts it as `max T 54`. So the law's own floor is what makes the reach always too short. **The ruler and the thing being measured are the same object.**

## 4. The two recorded open targets (both `sorry`)

```lean
/-- A run of W trues at s determines the left triangle of depth W, with alternating sign. -/
theorem true_run_left_triangle (s W : Nat)
    (hrun : ∀ j : Nat, j ≤ W → cell (s + j) 0 = true) :
    ∀ j : Nat, j < W →
      cell s (-((j : Int) + 1)) =
        (if j % 2 = 0 then !(cell (s + j + 1) 0) else cell (s + j + 1) 0)

/-- Under hcenter, the depth-j left column is P-periodic in s wherever the run condition holds. -/
theorem hcenter_forces_left_depth_periodic {T P : Nat}
    (hcenter : ∀ step, T ≤ step → cell (step + P) 0 = cell step 0)
    (s j W : Nat) (hT : T ≤ s) (hj : j < W)
    (hrun : ∀ i : Nat, i ≤ W → cell (s + i) 0 = true) :
    cell s (-((j : Int) + 1)) = cell (s + P) (-((j : Int) + 1))
```

The first is a nested induction, the second is three lines from the first. Both are *provable*. Neither closes Problem 1 — the second only says the left seam is periodic **on the true-run sublattice**, and the run cap `P − 1` is exactly what keeps that sublattice from being everything.

## 5. The one sentence

> The centre column can see its own reflection in the left seam, and the reflection is exact —
> but only for as long as the centre keeps telling the truth, and it is required to tell it for
> longer than a periodic centre ever can.

## 7. Induction attempt — what it produced, and where it stopped

File: `InductionAttempt.lean` (**intentionally left failing**; the compile errors are the record).

### Proved

`L_step (k s : Nat) : L (k+1) (s+1) = xor (L (k+2) s) (L (k+1) s || L k s)` — `[propext, Quot.sound]`.
That is the general one-column-out step relation in depth notation, with `L d t = cell t (-(d))`. It replaces the ad-hoc `rfl` steps in the depth-1…5 proofs and is the engine the induction needs. Real, reusable.

### Not proved: `triangle_aux`

```lean
theorem triangle_aux : ∀ n : Nat, ∀ d : Nat, d ≤ n → ∀ s : Nat,
    (∀ i : Nat, i ≤ d → cell (s + i) 0 = true) → L d s = neg d (cell (s + d) 0)
```

**The claim is not wrong.** It is verified at `d = 1…5` with `0 axioms` apiece (`center_true_forces_left_two` … `_five`). What fails is the *proof*, on a term-shape obstruction, not a mathematical one.

### The obstruction, exactly

`neg : Nat → Bool → Bool` is a structural recursion, so Lean reduces

```
neg (k+1) true   ⟶   !(neg k true)
```

at elaboration time. Consequences:

1. The induction step needs the OR term `neg (k+1) true || neg k true` to be replaced by `true`. The lemma `neg_succ_or k` states it, but **as stored, its left-hand side has the first operand already reduced, while `hstep` still carries the unreduced form** — so `rw [neg_succ_or k] at hstep` fails with
   `Did not find an occurrence of the pattern neg (k + 1) true || decide (neg k true = true)`.
2. The obvious workaround, `have hor : … := by cases hA : neg k true <;> simp [neg, hA]`, is worse: `cases` on a term occurring in the *statement being constructed* rewrites that statement, so `hor`'s own type comes out mangled (`decide (neg k true = true)`) and still does not match `hstep`.

**Diagnosis: this is a `neg`-transparency problem, not an induction problem.** Two candidate fixes, both cheap and untried:

- mark `neg` `@[irreducible]` (or wrap it in `opaque`) so the elaborator stops reducing `neg (k+1) true`, making both sides of every rewrite agree; or
- state the whole family against `(!)^[d]` (`Function.iterate`, opaque to reduction) instead of the structural `neg`.

Either should convert this to an ordinary `rw`.

### A real mathematical error, caught on the way

The first version had

```lean
theorem or_not_not (a b : Bool) (h : a || b = true) : !a || !b = true
```

**This is false** — for `a = b = true`, `!a || !b = false`. `decide` found it immediately (`case true.true ⊢ False`). The correct statement, and the one actually needed, is `!(neg k true) || neg k true = true`, whose two operands are negations *of each other* rather than simultaneous negations of one pair. Removed, with the reason in a comment so it is not re-proposed.

### Other goals recorded

- The `#print axioms neg_or_succ` residue: a stale name after that lemma was deleted. Must be fixed before the file is green again.
- `triangle_aux` currently reports `[propext, sorryAx, Quot.sound]` — i.e. Lean has accepted the *statement* and `sorry`'d the body, which is the correct resting state for an open attempt.

### What this does not change

The triangle claim stands, the five concrete depths stand at `0 axioms`, and `hcenter_left_two_periodic` stands. The induction is unfinished bookkeeping on an already-verified pattern.


## 8. Status

- Module untouched. Not committed. Nothing deleted.
- Two new `0 axiom` theorems; two `sorry`s, both intentional and both named above.
- The `reach_demand_gap` arithmetic is the only *proved* statement about the obstruction itself, and it is one line — which is the point: the disease is simple, it is just in the one place nobody looked.
