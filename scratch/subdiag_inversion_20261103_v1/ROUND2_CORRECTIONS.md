# Round 2 — corrections applied, and the transducer is already in the package

Two things this turn: apply the six corrections from the second review (including two still wrong
*inside* my own retraction document), and check the requested transducer layer before building it.

---

## A. The requested transducer layer already exists — third redundancy tonight

`TransducerRedundancy.lean` resolves all four by `#check`, from the existing import closure:

```lean
Rule30DrivenLeft.L : (Nat → Bool) → (Int → Bool) → Nat → Int → Bool
Rule30DrivenLeft.L_col0  : L c s t 0 = c t
Rule30DrivenLeft.cell_eq_L (T k p) (hp : p ≤ 0) :
    L (fun k => cell (T + k) 0) (fun p => cell T p) k p = cell (T + k) p
Rule30DrivenLeft.cell_eq_L_effective (T k p) (hp : p < 0) : … (effective boundary) … = cell (T + k) p
```

| requested object | what it is |
|---|---|
| `Φ^L` | `Rule30DrivenLeft.L` — left half driven by an arbitrary boundary column |
| `Φ^L_t(C(0..t-1))` | `L c s t (-1)` with `c k = cell k 0`; `L_col0` gives the boundary condition |
| "single-seed equivalence" | `cell_eq_L` — verbatim, for `p ≤ 0` |
| the effective (masked) form | `cell_eq_L_effective` — the `c t && c (t+1)` version |

The transducers' *properties* are there too: `barrier_exists`, `barrier_unique`,
`no_periodic_column` (no left column is eventually periodic under a periodic driver). The requested
layer is a re-identification.

The stated polynomial examples do check out by hand at `t = 0…3` against the real orbit
(`Φ^L`: `0`, `C₀`, `C₀∨C₁`, `C₀⊕(C₀∨C₁∨C₂)`; `Φ^R`: `0`, `C₀`, `C₀⊕C₁`) — so the construction is
correct, it is simply not new *here*.

## B. What *is* new and is now proved — `SingularGateTransducers.lean`, 11 decls, **0 axioms**

```lean
gate_eq          (L C R) : rule L C R = xor L (C || R)
gate_center_true (L R)   : rule L true R  = !L
gate_center_false(L R)   : rule L false R = xor L R
true_center_gate_law (L R o) : rule L true R = o ↔ L = !o
countSol_false        (L o) : countSol L false o = 1
countSol_true_compat  (L o) (h : o = !L) : countSol L true o = 2
countSol_true_incompat(L o) (h : o = L)  : countSol L true o = 0
centre_recurrence_via_neighbours (t) :
    cell (t+1) 0 = xor (cell t (-1)) (cell t 0 || cell t 1)
centre_recurrence_black (t) (h : cell t 0 = true)  : cell (t+1) 0 = !(cell t (-1))
centre_recurrence_white (t) (h : cell t 0 = false) : cell (t+1) 0 = xor (cell t (-1)) (cell t 1)
gate_law_as_seam_A      (t) (h : cell t 0 = true)  : cell t (-1) = !(cell (t+1) 0)
```

The last line matters for integrity: **the true-centre gate law, my §1r Seam A, and
`Rule30MaskedJen.left_of_black` at `i = 0` are one statement** — now written as a term of the first
proved from the third.

### The Finset fiber/rank theorem cannot live in this package

The submitted file opens `import Mathlib` and uses `Finset.univ.filter`, `Fintype.piFinset`,
`Finset.card_piFinset`, `Finset.prod_congr`, `Finset.pow_sum`, `Finset.sum_boole`. None resolve here:
`lake-manifest.json` requires only `rule30prize`; Mathlib is pulled only by `equivalents/`.

`countSol` is the Mathlib-free substitute at **scalar** level and carries all three cases. A
word-level port would count over `Fin P → Bool` by hand — feasible, **not done**, recorded as an
obligation.

---

## C. The six corrections, applied

### C1 — `right_black_run_step` is periodic-centre substitution, not a mechanism

Accepted. `cell (t+1) 1 = !(cell (t+P) 0)` is `left_of_black t 1` followed by rewriting
`cell t 0 → cell (t+P) 0` via `hcenter`. It does **not** establish that column 1 is periodic, nor
constrain run duration or recurrence. Relabelled.

### C2 — the rank claim needs its own theorem, and I had the column wrong

Accepted, and this is a real error. Two different gates:

| gate | `C` is | corank determined by |
|---|---|---|
| update at column **0** | the centre-column word | **centre** weight |
| update at column **1** (my lemmas) | the column-**1** word | **column-1** weight |

My four lemmas are the second row; my "target" referred to the first. **Not interchangeable.** And the
count describes right-input choices for a *finite block of local equations* — not full diagrams
compatible with the seed, the neighbouring updates, and an infinite tail.

### C3 — singular equations do not create a contradiction on their own

Accepted. At a black coordinate compatibility is `O_i ⊕ L_i ⊕ 1 = 0`, which **already holds** for an
actual evolution. With `L` unconstrained, `L = O ⊕ C ⊕ A_C R` satisfies every `R` — the submitted
`unrestricted_L_makes_all_R_feasible` is correct and it is the *limitation*, not a route.

So the missing result is not "the operator has a kernel." It is:

> the seed-sensitive constraints **and** hypothetical centre periodicity force an inconsistent
> right-hand side.

Not among my four declarations, and not among the submitted five.

### C4 — weight does not replace run structure

Accepted, with the reviewer's counterexample: `1100` and `1010` both have weight 2 and rank 2, but
impose their zero-residual requirements at **different positions**. Consecutive black cells give
overlapping temporal implications that counting discards. My "the operative statistic is weight `w`"
was wrong: weight is necessary, the mask geometry is the missing part.

### C5 — my proposed target had the wrong quantifier

Accepted. "Exhibit a `(P,w)` block that is unsatisfiable" shows only that *some* block is impossible.
The correct form is

> `∀ T, ∀ P > 0,  H(T,P) ⟹ the constraints forced by the actual single-seed orbit are inconsistent`

or a theorem excluding a *clearly identified restricted class*. The block cannot be chosen
independently of the hypothetical trace and the seed-compatible neighbourhood.

### C6 — two errors still standing inside my own retraction document

**(i) "Every leftward elimination has exactly one solution, always."**
`∂f/∂L = 1` guarantees a **single equation** has a unique left solution given the other inputs. **A
system** of left-permutive equations, plus boundary conditions, can still be inconsistent. The `≤1`
observation is about one equation at a time; I stated it as if it were about systems.

**(ii) "The finite kernel probe would report `T + P > 32`."**
Unsupported, and the counterexample is decisive: `c = (1110000)^∞` has `T = 0`, `P = 7`, and
`|ker₂(c)| = 21`, because `t ↦ 2t + r` acts **multiplicatively** on residues mod the odd part of `P`,
expanding the orbit by the multiplicative order of `2` mod `P_odd`. So there is **no** general bound
`|ker₂| ≤ T + P`. My estimate assumed additive action. And the converse error compounds it: a
period-2000 extension can imitate any chosen 1024-bit prefix, so "all slices distinct" does not
follow either — in either direction.

---

## D. Corrected checkpoint

| statement | status |
|---|---|
| gate algebra + 0/1/2 counts (scalar, Mathlib-free) | **proved**, 11 decls, `0 axioms` |
| centre recurrence `C(t+1) = L ⊕ (C ∨ R)` and both gated forms | **proved**, `0 axioms` |
| gate law ≡ §1r Seam A ≡ `left_of_black` at `i = 0` | **proved as a term** |
| transducers `Φ^L`, `Φ^R` and the single-seed equivalence | **already in the package** |
| finite-block fiber/rank theorem | **not in this package** (needs Mathlib); obligation recorded |
| `right_black_run_step` as a mechanism | **retracted** — periodic-centre substitution |
| rank/corank `w`, `2^w` survivors | **unproved**; and the column was wrong |
| weight replaces run structure | **retracted** — `1100` vs `1010` |
| my `(P,w)` target | **wrong quantifier**; needs `∀T ∀P` over the actual orbit |
| "leftward ⟹ always exactly one" | **retracted** — true per equation, false per system |
| "`ker₂` probe would show `T+P > 32`" | **retracted** — `(1110000)^∞` has `|ker₂| = 21` |

**Accurate checkpoint — and I agree with the reviewer's wording:** right-nonpermutivity is now
represented correctly. What remains is proving that the actual single-seed dynamics force a
compatibility failure under every hypothetical eventual centre period. That result is not in this
repository, not in this scratch folder, and not in either submitted package.