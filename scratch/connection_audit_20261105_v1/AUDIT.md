# Connection audit: `CandidateBridge.lean` → `CQ01Empty`

Commit audited: `9fb6c639500507f7e58d83acae78006b0ae2e3be` (`seam-exploration`).
Lean 4.35.0. Audit work only; no new recurrence proof, no forest run, no model change.

---

## Verdict

**Connection still open, at one named link.**

The chain `Unbounded010(survivor driver) → CQ01Empty` is **proved** (Links A, B, C, compiled below).
The chain from `Unbounded0110` on the ordinary centre column to that `Unbounded010` is **absent**, and
the intermediate object `Unbounded (aAnd c)` is a *different predicate* — refuted as an identification
by explicit counterexamples, not merely unproved.

---

## 1. The objects, quoted from source

| object | signature | path:line |
|---|---|---|
| `FinSupp` | `FinSupp (L : Nat → Bool) : Prop := ∃ W, ∀ k, W < k → L k = false` | `Rule30ZeroBoundary.lean:168` |
| `recon` | `recon a 0 t = false`; `recon a 1 t = a t`; `recon a (k+2) t = xor (recon a (k+1) (t+1)) (recon a (k+1) t ∨ recon a k t)` | `Rule30ZeroBoundary.lean:507` |
| `lam` | `lam a k := recon a k 0` | `Rule30ZeroBoundary.lean:517` |
| `zrow_zero_of_pos` | `1 ≤ k → zrow L 0 k = L k` | `Rule30ZeroBoundary.lean:74` |
| `realization` | `(∀ t, zrow (lam a) t 1 = a t) ∧ ∀ L, (∀ t, zrow L t 1 = a t) → zrow L 0 = lam a` | `Rule30ZeroBoundary.lean:551` |
| `u` | `u R s := drv altCol R (2*s+1) 1` | `Rule30PeriodTwoSideways.lean:280` |
| `Psi` | `Psi R := Theta (fun s => ! u R s)` | `Rule30PeriodTwoSideways.lean:283` |
| `empty` | `fun _ => false` | `Rule30PeriodTwoSideways.lean:459` |
| **`CQ01Empty`** | **`¬ FinSupp (Psi empty)`** | `Rule30PeriodTwoSideways.lean:463` |
| `CQ01Empty_of_CQ01` | `CQ01 → CQ01Empty` | `Rule30PeriodTwoSideways.lean:465` |
| `Occurs010` | `recon a (K+1) 1 = false ∧ recon a (K+2) 1 = true ∧ recon a (K+3) 1 = false` | `Local010Forcing.lean:120` |
| `Unbounded010` | `∀ W, ∃ K, W ≤ K ∧ Occurs010 a K` | `Local010Forcing.lean:124` |
| `recon_row1_010_forces` | `… → recon a (K+4) 0 = true` | `Local010Forcing.lean:89` |
| `aAnd` | `aAnd c t := c t && c (t+1)` | `CandidateBridge.lean:29` |
| `Occ` | `a K = false ∧ a (K+1) = true ∧ a (K+2) = false` | `CandidateBridge.lean:34` |
| `Occ0110` | `c K = false ∧ c (K+1) = true ∧ c (K+2) = true ∧ c (K+3) = false` | `CandidateBridge.lean:38` |

**Coordinates, fixed so they cannot drift:**

- `Occurs010 a K` reads **depths `K+1, K+2, K+3` at fixed time 1**. It is a predicate on
  `recon a`, *not* on `a`.
- `Occ a K` reads **indices `K, K+1, K+2` of the sequence `a`**, indexed by time.
- `recon a 1 t = a t` (depth 1, time varies) and `recon a k 1` (time 1, depth varies) are different
  slices. Neither is "row one" without qualification.

---

## 2. The identification FAILS — counterexamples, not warnings

`audit_connection.py`, on the single-seed centre column `c`:

```
Occ a K  vs  Occurs010 a K , first 120 indices
  aAnd  c : |Occ| = 9    |Occurs010| = 19    identical? False
  aNand c : |Occ| = 0    |Occurs010| = 12    identical? False

  in Occ only       (aAnd): [7, 14, 40, 46]
  in Occurs010 only (aAnd): [1, 21, 29, 32]
  first separator K = 7 : a[7:10] = [0,1,0]  so Occ holds
                          recon a [K+1..K+3] at time 1 = [1,0,0]  so Occurs010 fails

recon aAnd k 1 (depth varies, t=1): 000100011000001110001101011110010010
recon aAnd 1 t (time varies, k=1): 100110001000000100000011000011000110
same sequence? False
recon a 1 t == a t : True
recon a k 1 == a k : False
```

So `Occ` and `Occurs010` are different predicates on different slices, and
`Unbounded (aAnd c) ⟺ Unbounded0110 c` transfers to the original milestone **not at all** without a
further lemma that the counterexamples show cannot be a definitional identity.

Note also `aNand c`: `|Occ| = 0` but `|Occurs010| = 12`. The earlier claim "NAND has no `010`" holds
**only of the driver sequence**, not of the reconstruction. Second correction to my own report.

---

## 3. What IS proved — Links A, B, C (new, compiled)

`ConnectionLinks.lean`, run from `scratch/placeholder_theoretical_branches_20261101_v1`,
Lean 4.35.0, exit 0.

| declaration | statement | axioms |
|---|---|---|
| `lam_driver_eq_psi` | `∀ k, 1 ≤ k → lam (fun t => zrow (Psi R) t 1) k = Psi R k` | `[propext, Quot.sound]` |
| `finSupp_lam_iff` | `FinSupp (lam a) ↔ ∃ W, RowZeroFinite a W` | **none** |
| `cq01Empty_of_unbounded_driver` | `(hforces) → Unbounded010 (fun t => zrow (Psi empty) t 1) → CQ01Empty` | `[propext, Quot.sound]` |

No `sorryAx`. No axiom introduced. No hypothesis restates the conclusion.

**Link A** is the identification the previous report *assumed*: the driver of the reconstruction of
the survivor is `fun t => zrow (Psi R) t 1`, and reconstructing from it returns `Psi R` at every depth
`≥ 1`. Proof: `realization` gives `zrow (Psi R) 0 = lam a`; `zrow_zero_of_pos` converts it to pointwise
equality above depth 0. Depth 0 never matters for `FinSupp`, so it need not be settled.

**Link B** is definitional (`lam a k = recon a k 0`), recorded so the `RowZeroFinite` / `FinSupp`
re-association is explicit rather than implied.

**Link C** composes: `hocc W` gives a witness `K ≥ W`; `hforces` turns row-1 `010` into
`recon a (K+4) 0 = true`; `hW` says that cell is `false`; contradiction; hence `¬ FinSupp (Psi empty)`.

The `hforces` hypothesis is `recon_row1_010_forces` from `Local010Forcing.lean:89`. It is **proved**;
that file sits in `scratch/` on no lake path, so it cannot be imported here and is carried as a named
hypothesis. **It is not an open obligation.**

---

## 4. Missing-lemma ledger

| Link | Candidate statement | Type | Status |
|---|---|---|---|
| A | `lam (fun t => zrow (Psi R) t 1) k = Psi R k` for `k ≥ 1` | **proved theorem** | ✅ compiled |
| B | `FinSupp (lam a) ↔ ∃ W, RowZeroFinite a W` | **definitional** | ✅ compiled, 0 axioms |
| C | `Unbounded010` of survivor driver ⟹ `CQ01Empty` | **proved theorem** (modulo import-scope hypothesis) | ✅ compiled |
| **D** | `Unbounded0110 c → Unbounded010 (fun t => zrow (Psi empty) t 1)` | **open** | ❌ absent |
| D1 | `Unbounded0110 c ↔ Unbounded (aAnd c)` | proved, other branch | ✅ `CandidateBridge.lean` |
| D2a | **pointwise** identification `Occ (aAnd c) K ↔ Occurs010 (aAnd c) K` | **refuted** | ❌ `K = 7` witness |
| D2b | **unbounded** implication `Unbounded (aAnd c) → Unbounded010 (aAnd c)` | **NOT established** — neither proved nor refuted by this audit | ⬜ open |
| D3 | centre `c` = `fun t => zrow (Psi empty) t 1` | **false / unproven** | ❌ different objects |
| E | `CQ01 → CQ01Empty` | proved in source | ✅ `CQ01Empty_of_CQ01` |

**Correction (this revision).** An earlier version of this table listed D2b as *false*, citing the
`K = 7` witness. That was an overreach. The `K = 7` witness shows the two occurrence predicates are
not pointwise interchangeable; it does **not** refute the implication between their *unbounded*
occurrence properties. To refute D2b one would need a sequence `c` whose AND driver has temporal `010`
at arbitrarily large indices **and** whose reconstructed time-1 row eventually avoids depthwise `010`.
A single-index disagreement establishes neither condition. The correct entry is therefore:

> **D2a** (pointwise identification): refuted by the supplied witness.
> **D2b** (unbounded-occurrence implication): not established by this audit.

This does not rescue the ordinary-centre route — it prevents declaring another implication false on
insufficient evidence. (The commit message at `b8e53a8` already used the narrower wording "false as an
identification"; the ledger row did not.)

**Link D remains the only gap that matters** for the centre-column branch. It cannot be discharged by
substituting `aAnd c` for the survivor driver: D2a shows the two predicates differ pointwise, and D3
shows the two sequences are different objects.

D3 is not merely unproven but evidently false as stated: `fun t => zrow (Psi empty) t 1` equals
`alt (fun s => ! u empty s)` by `Psi_col`, whereas `c` in `CandidateBridge.lean` is the ordinary
single-seed centre column. **That identification is the load-bearing error in my previous report.**

---

## 5. Status statement

- **`Unbounded0110` (ordinary centre column) → `CQ01Empty`: OPEN at Link D.**
- **`Unbounded010` (survivor's own driver) → `CQ01Empty`: PROVED** (Links A, B, C).
- The original open target is unchanged and now stated against source:
  **`Unbounded010 (fun t => zrow (Psi empty) t 1)`**.

The `0110`-on-the-centre-column investigation is a **separate research branch** pending Link D. It is
not the milestone. The previous report's sentence "the target is now infinitely many `0110` in the
centre column" is **withdrawn**.

---

## 6. Corrections to my previous report

1. **Withdrawn:** "the target is now infinitely many `0110` in the centre column." That re-encodes a
   *different* driver's occurrence problem (D1), not the original milestone (D).
2. **Corrected:** "NAND has no `010`" — true of the driver sequence, false of the reconstruction
   (`|Occurs010| = 12` for `aNand`).
3. **Corrected:** "the forest is not capacity-limited" overstated. Accurate form: the extraction
   establishes substantial binary-input branching capacity (99/100 positions live, median 58 per tree,
   209,136/407,928 leaves reachable) and rules out the all-trees-collapse story. It does not establish
   sufficient capacity for any particular prediction or distinction.
4. **Corrected:** "arrangement sensitivity carries no Rule 30 content" → "arrangement sensitivity
   alone does not establish Rule-30-specific content". The measurements cannot support the stronger
   claim.
5. **Corrected:** "unreachable from the kit" and "readout transfer refuted" were too broad. Not finding
   a lemma is not proving non-existence; a finite-abstraction no-go does not exclude every progress
   argument; a readout failing to distinguish *the tested streams* is not a theorem about every readout.
6. **Noted:** the observed `30/397 ≈ 0.0756` for `0110` is a finite frequency to compare against the
   `1/16 = 0.0625` iid benchmark with overlap handling — not a recurrence theorem.

---

## 7. Files and verification

| file | purpose |
|---|---|
| `audit_connection.py` | separates `Occ` from `Occurs010`; produces the `K = 7` counterexample |
| `ConnectionLinks.lean` | Links A, B, C; `#print axioms` at end of file |
| `AUDIT.md` | this document |

Commands actually executed in this session:

```
cd scratch/placeholder_theoretical_branches_20261101_v1
lake env lean ../connection_audit_20261105_v1/ConnectionLinks.lean     # exit 0
```

Axioms: `lam_driver_eq_psi` → `[propext, Quot.sound]`; `finSupp_lam_iff` → none;
`cq01Empty_of_unbounded_driver` → `[propext, Quot.sound]`. No `sorryAx`. These are **newly executed**
checks at commit `9fb6c63`, not older reported runs.

---

## 8. Composition with the supplied corollary supplement

Supplied file: `C:\Users\walla\Downloads\physics\CQ01EmptyCorollaries.append.lean` (3,590 bytes).

**As shipped it does not compile, and its failure mode is silent.** Concatenated after
`ConnectionLinks.lean` and run with `lake env lean`:

```
:141 error: Tactic `simp` failed: maximum recursion depth has been reached
:206 error: unknown tactic
:202 error: unsolved goals
   havoid : ¬∃ W, ∀ K, W ≤ K → ¬ Occurs010 survivorDriver K
   W : Nat
   ⊢ ∃ K, W ≤ K ∧ Occurs010 survivorDriver K

recon_row1_010_forces_closed      depends on axioms: [sorryAx]
cq01Empty_of_unbounded010_closed  depends on axioms: [propext, sorryAx, Quot.sound]
cq01Empty_of_strict_occurrence    depends on axioms: [propext, sorryAx, Quot.sound]
cq01Empty_of_eventual_occurrence  depends on axioms: [propext, sorryAx, Quot.sound]
cq01Empty_of_search_horizon       depends on axioms: [propext, sorryAx, Quot.sound]
cq01Empty_of_no_avoiding_tail     depends on axioms: [propext, sorryAx, Quot.sound]
```

So the five corollaries would appear in a summary as proved while depending on `sorryAx`. That is
exactly the failure the project's hygiene rules exist to catch.

### Two defects, both repaired

| defect | cause | repair |
|---|---|---|
| `boolean_forcing_closed` diverges | `cases a <;> … <;> cases e <;> simp_all` exceeds max recursion depth | explicit rewriting: `rw [h0] at h1; rw [h1] at h2; rw [h0] at h2; rw [h2]; cases a <;> cases b <;> rfl` |
| `cq01Empty_of_no_avoiding_tail` fails | `by_contra` is not available in core Lean 4 without Mathlib | explicit `cases Classical.em (∃ K, W ≤ K ∧ Occurs010 …)` |

The `rfl` unfoldings of `recon` at `K+2`, `K+3`, `K+4` **do** elaborate — `K + 2` with a numeral
reduces. That part of the supplement was correct.

### Boolean content, checked rather than assumed

The supplement's header calls the pattern `c ⊕ (b ∨ a)` etc. The actual content with
`h0 : c = xor false (b || a)` is `c = b ∨ a` — **not** the negation. Then `d = ¬(c ∨ b) = ¬c`
because `b ≤ c`, and `e = d ∨ c = ¬c ∨ c = true`. The repair states this explicitly.

### Verified composition (`CQ01EmptyCorollaries_FIXED.append.lean`)

```
cd scratch/placeholder_theoretical_branches_20261101_v1
lake env lean ../connection_audit_20261105_v1/ConnectionLinks_Composed.lean     # EXIT=0

lam_driver_eq_psi                 [propext, Quot.sound]
finSupp_lam_iff                   (none)
cq01Empty_of_unbounded_driver     [propext, Quot.sound]
recon_row1_010_forces_closed      (none)                      <-- no sorryAx
cq01Empty_of_unbounded010_closed  [propext, Quot.sound]       <-- V1, no hforces premise
cq01Empty_of_strict_occurrence    [propext, Quot.sound]       <-- V2
cq01Empty_of_eventual_occurrence  [propext, Quot.sound]       <-- V3
cq01Empty_of_search_horizon       [propext, Quot.sound]       <-- V4
cq01Empty_of_no_avoiding_tail     [propext, Classical.choice, Quot.sound]   <-- V5
```

**The composition is green.** V1 no longer carries an `hforces` premise: the corollary is

```lean
theorem cq01Empty_of_unbounded010_closed
    (hocc : Unbounded010 survivorDriver) : CQ01Empty
```

with `survivorDriver := fun t => zrow (Psi empty) t 1`.

### What this does and does not settle

- **Does settle:** the engineering task. The components are no longer merely "separately proved with
  composition pending" — the composition is compiled, and `hforces` is discharged by a theorem rather
  than carried as a premise.
- **Does not settle:** occurrence. Every variant still has an explicit mathematical hypothesis, and no
  variant establishes `Unbounded010 survivorDriver` for the actual survivor.
- **Axiom-ledger note (the reviewer's point stands):** an explicit theorem argument is a premise, not
  an axiom dependency, so `#print axioms` on the *old* Link C could never certify `hforces`. That is
  now moot for V1 because `recon_row1_010_forces_closed` reports **no axioms** and is used directly.
- V5 uses `Classical.choice` via `Classical.em`; V1–V4 do not.

### Which variant to use next

V3 (`cq01Empty_of_eventual_occurrence`) and V5 (`cq01Empty_of_no_avoiding_tail`) are the useful
interfaces: V3 allows a finite initial exception, which any prefix computation will produce; V5
matches the shape of a contradiction argument whose target is the negated tail. V4 is the most flexible
for a search argument with an unbounded horizon function.