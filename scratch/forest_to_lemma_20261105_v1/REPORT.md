# From forest predicates to a Rule 30 lemma — extraction, bridge, and ledger

Date: 2026-11-05. Model `grok_400_trees.py`, sha256 raw `1cded468…7791` (LF-normalised `83db0bd4…263f`).
Rule 30 dynamics and the model unchanged. Prior probes and reports preserved. New work is here only.

---

## 1. What the forest can actually do — capacity, not turnover

The question the prompt insists on: **what task is the signature supposed to perform?**
Answer: **none.** It is an EEG regression model, never trained on a Rule 30 task, so leaf turnover
measures *input sensitivity*, not performance. The right capacity question is "how much of the input
can it see".

On raw binary input the encoding is `bit b ↦ b − 0.5 ∈ {−0.5, +0.5}`, and every split
`features[i] <= t` reduces **exactly** to one of three cases:

| threshold | reduction |
|---|---|
| `t < −0.5` | **IMPOSSIBLE** — body never taken |
| `−0.5 ≤ t < +0.5` | **`bit_i == 0`** |
| `t ≥ +0.5` | **TAUTOLOGY** — body always taken |

Measured over all 400 trees (`extract_predicates.py` → `capacity_summary.json`):

```
leaves in source            : 407928
leaves REACHABLE on binary  : 209136   (51.3 %)
positions ever live         : 99 of 100     (all but feature 61)
trees constant on binary    : 0 of 400
live-bit count per tree     : min 20   median 58   max 78
trees with n_live <= 5      : 0 of 400
```

**The forest is not capacity-limited on this input.** 99 of 100 positions live, median 58 per tree,
half the leaves reachable. So the 90.3 % leaf turnover measured in the matched-density probe is
*genuine* arrangement sensitivity, not a degenerate-model artifact. It also carries no Rule 30
content, as both probes reported.

Recorded separately: half the leaves are unreachable on binary input, so the model has substantial
behaviour binary windows can never elicit.

---

## 2. The extraction that mattered: a sign error in my own earlier work

The stated target is `proved constraints on a_Ψ + eventual avoidance of row-1 010 ⟹ ⊥`.

The repository's effective driver (`Rule30DrivenLeft.cell_eq_L_effective`, line 254):

```lean
L (fun k => center (T + k) && center (T + k + 1)) (fun p => cell T p) k p = cell (T + k) p
```

So **`a t = center t && center (t + 1)` — an AND.**

An earlier script of mine built `a` as its **negation** and reported "`a` contains no `010` anywhere".
True for NAND, **false for the driver the repository uses**. Both reported so the discrepancy cannot
be mistaken for a finding:

```
010 occurrences in a = AND(c_t,c_t+1)   : 30
010 occurrences in a = NAND(...)        : 0
```

`CandidateBridge.lean` pins both directions as kernel-checked theorems.

---

## 3. The bridge — proved, not assumed

```
010 in a at K   ⟺   the centre column has 0110 at K
```

Four cases, no search: `a(K+1) = 1` forces `c(K+1) = c(K+2) = 1`; then `a(K) = c(K)` and
`a(K+2) = c(K+3)`, so `a = 0,1,0` exactly when `c = 0,1,1,0`.

Empirically exact on the single-seed centre column (`bridge_check.py`):

```
010 positions in AND-driver : 30
0110 positions in centre    : 30
POSITIONS MATCH             : True
first witness K = 7 : centre[7:11] = [0,1,1,0]   a[7:10] = [0,1,0]
```

Kernel-checked (`lake env lean CandidateBridge.lean`, Lean 4.35.0, exit 0):

| theorem | statement | axioms |
|---|---|---|
| `occ_and_iff_occ0110` | `Occ (aAnd c) K ↔ Occ0110 c K` | `[propext]` |
| `occ_nand_never` | `¬ Occ (aNand c) K` | `[propext]` |
| `unbounded_and_iff_unbounded0110` | `Unbounded (aAnd c) ↔ Unbounded0110 c` | `[propext]` |

**Honest status:** correct, and *re-encodings*. `occ_and_iff_occ0110` holds for **every** sequence
`c`, not just a Rule 30 centre, so it carries no dynamical information. Its value is that it names
the right object: the target is now a statement about the centre column, not about a driver.

---

## 4. What the target becomes, and where it still fails

Before the bridge: `+ eventual avoidance of 010 in a ⟹ ⊥`
After the bridge: **infinitely many `0110` in the Rule 30 centre column** must be proved.

It is unreachable from the current kit, for concrete reasons:

**No proved constraint on the centre column bounds `0110` frequency.** The kit proves
`center_black_lt` (black cells lie inside the first period), `center_frequency_interval` (density ~1/2
in windows), `no_periodic_column` (no left column is eventually periodic), `nine_black` (a 9-run
imposes structure). None forces infinitely many `0110`.

**The constituent probabilities are available and useless.** `a = AND(c_t, c_{t+1})` has density
`≈ 1/4` under the measured ≈1/2 centre density, and the measured `010` rate in `a` is `30/397 ≈ 0.076`
— no excess over the dependent-occurrence baseline. So "`0110` occurs at the coin rate" is what is
measured, and "`0110` occurs infinitely often" does not follow from it.

**The forest cannot supply it.** The `010`-return experiment showed the forest does not separate real
from coin-driven return streams (real-vs-coin leaf distance `0.0818 <` real-vs-real `0.0840`). Even if
it did, a readout of a window cannot transfer non-periodicity back to a column
(`EC-READOUT-NOT-LEVER`). And it was never trained on anything relevant, so there is no "learned
invariant" to extract — now measured, not asserted.

---

## 5. Candidate ledger

| # | statement | status | evidence |
|---|---|---|---|
| C1 | `010` in `aAnd` ⟺ `0110` in `c` at the same index | **kernel-checked** | `occ_and_iff_occ0110`, `[propext]` |
| C2 | `aNand` contains no `010` | **kernel-checked** | `occ_nand_never`, `[propext]` |
| C3 | `Unbounded aAnd ⟺ Unbounded0110 c` | **kernel-checked** | `unbounded_and_iff_unbounded0110` |
| C4 | forest reads 99/100 positions, median 58/tree, 51.3 % leaves reachable | **computed, exhaustive over the parsed model** | `capacity_summary.json` |
| C5 | `0110` occurs at 30 positions in the first 397 of the centre column | **measured (prefix)** | `bridge_check.py` |
| C6 | `0110` occurs **infinitely often** in the centre column | **OPEN — this is the target** | nothing in the kit bounds it |
| C7 | forest separates real `010`-returns from coin returns | **measurement says NO** | `forest_010_returns_20261105_v1/REPORT.md` |
| C8 | a window readout can transfer non-periodicity to the centre | **refuted** | `EC-READOUT-NOT-LEVER` (Jen) |

**C6 is not proved, and no declaration here assumes it.** `Unbounded0110` appears only as a
definition and as the RHS of C3. No axiom, no `sorry` counted as a proof.

---

## 6. Counterexamples collected (useful results, not obstacles)

1. **The NAND reading is refuted.** `a = !(c_t && c_{t+1})` has zero `010` at every index —
   kernel-checked (C2). Any theorem phrased "`a` avoids `010`" is about the wrong sign.
2. **Smallest concrete witness for the AND reading:** `K = 7`, centre `[7:11] = 0,1,1,0`,
   `a[7:10] = 0,1,0`. Any claim the AND driver avoids `010` fails here.
3. **Depth-1 vs time-1 confusion, resolved.** `recon a 1 t = a t`, so *depth* 1 of the
   reconstruction **is** the driver. Census over the first 150 positions:

   | object | `010` count |
   |---|---|
   | depth 1 (AND driver) | 30 in 397 |
   | depth 1 (NAND) | 0 |
   | depths 2..12 | 24, 5, 11, 9, 20, 15, 24, 4, 20, 21, 13 |
   | time rows 0..7 | 15, 15, 26, 21, 22, 15, 19, 14 |

   So "row-1 `010`" is meaningful under only one coordinate choice; under the other it is either
   vacuous (NAND) or a different sequence (any depth ≥ 2, any time).
4. **209,136 of 407,928 leaves reachable** is a count on binary input only; the rest are reachable
   on continuous inputs.

---

## 7. Why no refinement produced a dynamics lemma

Each of the three shapes was tried; each failed for a stated reason:

- **Preservation.** No tree-path predicate is preserved by the Rule 30 update: tree paths are
  predicates on a 100-bit slice, while the update needs the two exterior bits. A 100-cell window does
  not evolve autonomously and the forest never sees the boundary.
- **Forcing.** The strongest available is C1, which forces `0110` in `c` from `010` in `a` **at the
  same index** — a syntactic identity with no time displacement, so it forces nothing beyond a cutoff.
- **Progress.** Needs an iterable ranking on centre-column states. The kit's ranking machinery was
  shown non-finite (`no_finite_abstract_ranking`), and the only quantitative handle
  (`center_black_lt`, first-period bound) caps rather than iterates.

The bridge is real, cheap and correct, and it moves the target from a driver statement to a
centre-column statement — but it does not move it closer to a proof.

---

## 8. Files

| file | purpose |
|---|---|
| `extract_predicates.py` | parses all 400 trees, applies the exact binary reduction, counts reachable leaves and live positions |
| `capacity_summary.json` | per-tree live bit sets, reachable/source leaves, model hash |
| `census_010_by_coordinate.py` | `010` census by depth and time; **contains my NAND sign error, kept for the record** |
| `bridge_check.py` | exact `010`↔`0110` correspondence, 30 = 30 |
| `CandidateBridge.lean` | C1, C2, C3 — three kernel-checked theorems, `[propext]` only |
| `cap_out.txt` | run of record for the capacity measurement |

Build: `lake env lean CandidateBridge.lean` from
`scratch/placeholder_theoretical_branches_20261101_v1`, Lean 4.35.0, exit 0, axioms `[propext]`.