# What is actually closed, and at what strength

Commit `b222517`. Every entry is labelled by the strength of the closure, because the difference
between "proved impossible" and "not achievable with the current toolkit" is the thing this project
kept getting wrong.

---

## A. Unconditionally closed — kernel-checked, no hypotheses

### A1. The Sub-25 witness family. **Dead.**

```lean
def PeriodicCenterSub25Witness (T P : Nat) : Prop :=
  ∃ W t u, T ≤ t ∧ t < u ∧ 54 ≤ u ∧ t % P = u % P ∧ BandAgree W t u ∧ u ≤ W + 25
  -- ...GeneralPeriodAndBlockTree:5801

theorem not_periodicCenterSub25Witness (T P : Nat) : ¬ PeriodicCenterSub25Witness T P
  -- :5828 — no hypotheses at all
```

Root cause: `bandAgree_imp_add_twenty_five_lt` (`:5776`)

```lean
theorem bandAgree_imp_add_twenty_five_lt {W t u} (htu : t < u) (hu54 : 54 ≤ u)
    (hband : BandAgree W t u) : W + 25 < u
```

The witness demands `u ≤ W + 25` while agreement forces `W + 25 < u`. It is **self-contradictory**.
No theorem, however clever, can produce one.

Therefore every declaration concluding `PeriodicCenterSub25Witness T P` demands an object that cannot
exist:

| declaration | line |
|---|---|
| `center_not_eventually_period_ge_three_of_sub25_witness` | 5833 |
| `center_not_eventually_period_ge_three_of_sub25_window_witness` | 5857 |
| `concrete_pool_cumulativeDiscardCount_bound_implies_sub25Witness` | 8642 |

**This closes the entire §1n–§1p backbone** — the pool-refinement / attrition / Sub-25 architecture
spanning thousands of lines. The largest closure in this sequence, and not a judgement call: the
witness predicate is unsatisfiable by construction.

### A2. Active-cone / light-cone loss bounds. **Dead.**

```lean
theorem activeConeCount_ge_length_sub_one_of_bandAgree_sortedLt (W : Nat) : ...
  -- :9190,   |L| - 1 ≤ |{t ∈ L : W < t}|
theorem minority_bound_le_activeConeCount_of_bandAgree_sortedLt (W : Nat) (L : List Nat) : ...
  -- :9212,   |L|/2 ≤ |L| - 1 ≤ A(W)
```

Dominated by majority retention at every step. No cumulative loss bound improves via light-cone
counting.

### A3. Pointwise transfer from the centre column to the survivor. **Dead.**

Verified by counterexample (`audit_connection.py`, `K = 7`):

```
Occ a K  vs  Occurs010 a K , first 120 indices
  aAnd  c : |Occ| = 9    |Occurs010| = 19    identical? False
  aNand c : |Occ| = 0    |Occurs010| = 12    identical? False
  first separator K = 7 : a[7:10] = [0,1,0] so Occ holds,
                          recon a [8,10] at time 1 = [1,0,0] so Occurs010 fails
```

Depth-indexed and time-indexed occurrence are different predicates. No definitional transfer.

---

## B. Collapsed onto the target — not closed, but cannot be a sub-lemma

Each satisfies `hcenter → ¬X`, so `X` is a sufficient condition for `¬hcenter`: proving `X` **is**
proving Problem 1. None is impossible.

| target | proved | source |
|---|---|---|
| `hObstruct` (final 2→1 split obstruction) | `hcenter → ¬hObstruct` | `periodic_center_imp_not_last_split_obstruction` |
| `D(K) + 2 ≤ K` (retention) | `hcenter → D = K − 1` | `concrete_pool_exact_singleton_survival…`:9047 |
| `FixedLagRecurrenceCertificate` | `hcenter → ¬cert` | `fixed_lag_recurrence_certificate_refutes_periodic_center`:9582 |

**A** entries are doors welded shut; **B** entries are doors that open onto the target itself.

---

## C. Not closed — the live space

1. **`RecurrenceObligation`** — `∃ W0, ∀ W ≥ W0, ∃ K ≥ W, (r(K+1), r(K+2), r(K+3)) = (0,1,0)` with
   `d(t) = zrow (Psi empty) t 1`, `r(k) = recon d k 1`. Nothing here touches it.
2. **Any new unconditional fact about Rule 30.** Every dynamical lemma in the module is stated under
   `hcenter`, so none can contribute to an unconditional statement. A gap in the toolkit, not a proven
   impossibility — the phrase "unreachable from the kit" was withdrawn for that reason.
3. **The certificate route on `T_W`** — `checkCertTree_sound` (`Rule30DeltaSliceCertificateChecker:628`)
   already demonstrates the needed shape: a finite, fully-pruned tree yields a universal statement.
   Transferring that shape is open and unimpeded.
4. **R7** — whether `alt_even` alone forces unbounded `010`. Open; the tree grows to `n = 20` and no
   uniform extension block of length ≤ 3 exists.

---

## D. Net effect on the roadmap

**The previously written roadmap is closed. The problem is not.**

- "pool refinement → total attrition → Sub-25 witness → contradiction" **cannot work** (A1). Its
  central object does not exist.
- "improve the loss bound via light-cone counts" **cannot work** (A2).
- Three further routes are **collapsed onto the target** (B): restatements, not steps.

What remains usable from the sequence:

1. **A named target with a compiled consumer** — `RecurrenceObligation → CQ01Empty`, `EXIT=0`, with
   `hforces` discharged in `ConnectionLinks_Composed.lean`.
2. **A proved structural constraint** — `d(2s) = true` for every `s` and every right half
   (`survivorDriver_self_even`), plus `recon d 2 t = xor (d (t+1)) (d t)` and
   `recon d 2 (2s) = !(d (2s+1))` at zero axioms.
3. **A proved certificate format** — `checkCertTree_sound` as the shape a `T_W` termination proof
   must produce.
4. **A negative map** — the closures above, so no further agent re-derives them.

Nothing in A, B, C closes Problem 1. Two of the roadmaps actually written are provably non-viable,
which is the only kind of progress available so far: it removes work, not distance.

---

## E. Reported elsewhere, not re-verified in this session

Listed so they are not mistaken for fresh kernel checks:

- `no_col_minus_one_periodic` — no left column is eventually periodic.
- `nontrivial_orbit_no_period` — period exceeds the number of black cells.
- `μ4 ≡ 1 (mod 16)` for `μ = aₙ − 1`.
- `not_finSupp_Psi_of_eventuallyPeriodic`, `not_finSupp_Psi_of_R2`
  (`Rule30PeriodTwoSideways:314`, `:348`).

Re-check against source before citing any of these as a closure.