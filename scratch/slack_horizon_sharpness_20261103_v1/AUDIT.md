# AUDIT of README.md — independent, 2026-11-03

Scope: I did not rerun the build or the probes. Findings come from reading the restored README, the surviving artifacts (`SlackHorizonSharpness.lean`, the `.py`, the `.wls`, the 36 KB JSON), and the module at `94a1023`. Each claim is tagged with its evidence.

Four corrections. The first is a documentation-truthfulness bug, the second removes an unsupported phrase, the third closes a route the README only deprioritises, the fourth is a reproducibility requirement.

---

## A1. `early_collapse_witness_54_3_4` does not exist — the header claimed it

**Evidence.** `SlackHorizonSharpness.lean:19` asserted:

```
2. **`early_collapse_witness_54_3_4` (`0 sorryAx`, `0 Classical.choice`)**
```

but the file contains no such theorem. A search returns witness declarations only at line 110 (`early_collapse_witness_2_2_4`) and axiom gates only at 114–116. The session transcript shows what happened:

```
SlackHorizonSharpness.lean:92:2: error: (deterministic) timeout at `whnf`,
  maximum number of heartbeats (800000) has been reached
'...slack_horizon_at_k_eq_P_forces_u_eq_U' depends on axioms: [propext, Quot.sound]
'...early_collapse_witness_54_3_4' depends on axioms: [sorryAx]
```

So the `54_3_4` example timed out and was **replaced**, not repaired, by a smaller example. The report's gate list printed only the replacement, omitting the failed one.

**Consequence.** The artifact documented a theorem it did not contain. Under this project's rule — a file may never claim more than it proves — the header line was corrected (line 19 now records the attempt, the timeout, and the replacement).

**Also:** the `54_3_4` row of the table is **not** kernel-verified. The table is 14 computational results; exactly one small example is proved in Lean. Different evidence classes; the README should not blur them.

---

## A2. "Maximally chaotic" is not established, and is not needed

**Evidence.** The README attributes the collapse to "Rule 30 columns are maximally chaotic" near the centre. The measurements establish **early separation of the candidate pools**; they measure no entropy, no correlation decay, no complexity.

**And the observation is fully explained without any chaos claim, by counting.** `refinePoolStep` keeps the larger of the two `poolBit` classes, so `|refinePoolStep W L| ≥ ⌈|L|/2⌉` (`refinePoolStep_invariants`). Reaching a singleton from `K` therefore needs at least `⌈log₂ K⌉` splits. Against the table:

| `K` | `⌈log₂ K⌉` (min splits to reach 1) | observed `first_1_W` |
|---:|---:|---|
| 4 | 2 | 2, 2, 6 |
| 8 | 3 | 3, 3, 4, 5, 5, 5, 6, 7, 7, 8 |
| 16 | 4 | 8 |

Every observed value is `≥ ⌈log₂ K⌉`, exactly as the pigeonhole bound requires. The data is **consistent with, and no stronger than, counting**. Correct statement:

> The pool reaches a singleton within `first_1_W ∈ [2, 8]` columns for `K ≤ 16`, which is at least the `⌈log₂ K⌉` splits that majority retention forces. The data confirms fast separation; it is no evidence of chaoticity and needs no such hypothesis.

What the data *does* add beyond counting is the **clustering**: the forced splits all occur in the first few columns rather than spread over the horizon. That is real and worth keeping — stated as clustering, not chaos.

---

## A3. The inward-refinement test is not merely deprioritised — its bridge is already closed

The natural follow-up was to refine inward from the outer light-cone edge, where the Sub-25 bound bites, and test whether `≥ 2` survivors persist past `d = 25`. The proposed subdiagonal signature is `a_t(d) = cell(t, −t + d)`.

**Coordinate mismatch (as raised in review).** `BandAgree W t u` compares the **same** spatial column at two times: `cell t (−(d+1)) = cell u (−(d+1))`. The signature `a_t(d)` compares **different** spatial columns for distinct `t, u`, since `−t + d ≠ −u + d`. Retention under a moving-frame signature therefore does not deliver `BandAgree`, centre agreement, or the H4 recurrence. A bridge is required.

**The bridge exists in the repository, and it is proved unreachable.** The lemmas that would carry subdiagonal agreement back to fixed-column agreement are:

- `bandAgree_synchronizes_subdiag_pair_forever` (33g) — forward;
- `not_bandAgree_of_subdiag_pair_discrepancy` (33h) — contrapositive.

Both require the width condition `(t − k) + 2 · (2 ^ ((k + P) / 2) − 1) ≤ W`, and `no_sync_window_within_period` (Theorem 35cz, §1t) proves it **unsatisfiable for every `P ≥ 3`** once `W ≤ P − 1` holds — which `run_length_le_period_sub_one` (35cy) guarantees. That is the content of `seam_band_cannot_trigger_synchronization` (35da).

**So:** record the inward test as **pre-emptively refuted**, not deferred. Filing it as "deprioritised" invites someone to re-propose it and re-derive 35cz.

---

## A4. Tie-breaking is fixed by the definition, not a free parameter

Replicating the first configuration requires knowing the tie-break. It is determined by the code:

```
refinePoolStep W L :=
  match decide ((L.filter (fun t => !(poolBit W t))).length ≤ (L.filter (poolBit W)).length) with
  | true  => L.filter (poolBit W)
  | false => L.filter (fun t => !(poolBit W t))
```

On a tie (`#false = #true`) the `decide` is `true`, so the **true** class is kept. The canonical operator is therefore *true-preferred*, and the false-preferred variant yielding `[54, 63]` is a **different pool operator**, not a different setting of the same one. External replication must cite this definition; a difference in last-pair is a difference in the operator, not in the data.

---

## A5. Correction to my own earlier claim

I previously wrote that the light-cone argument shows there is "no finite memory in this sampling." That is stronger than the argument supports. `windowRadius c = |c| + 1` shows the causal window **grows** (`1 + n·P` after `n` periods). Concluding that *every* compressed or finite-state representation is impossible needs a separate argument that has not been given. Correct, narrow claim:

> The naive finite-state argument for the one-free-bit case is dead; the causal window grows linearly. Whether some other compression exists is open.

---

## Status of the summary claims, restated

| Claim as written | Corrected status |
|---|---|
| "Center-outward survival arc closed empirically **and in Lean**" | The `k = P` survival expectation fails in all 14 tested configurations. One small example plus one general persistence lemma are kernel-checked. **No universal impossibility is claimed.** |
| "Rule 30 columns are maximally chaotic" | Fast separation observed; fully consistent with the `⌈log₂ K⌉` counting bound. No chaos claim. |
| "Outcome B in 14/14 ⇒ pool route closed under `hcenter`" | These are tests of the actual orbit at selected times. They cannot refute a theorem whose premise is infinite-tail periodicity. Evidence against an unconditional heuristic; not a proof. |
| Three DynaFlux connectors | Failures of three **specific constructions** (`EC-DF-1..3`). Not a statement that DynamicFlux cannot contribute. |
| Inward-edge test: "deprioritise" | Pre-emptively refuted by 35cz/35da. |

---

## What survives, and is worth keeping

None of the above erases the results. Three things stand:

1. **`EC-POOL-DIRECTION` is correct and useful.** `bandAgree_eval_subdiag_eq` confirms a band only constrains the window `[u−W, u)`, so refinement walking outward from column −1 is nowhere near where the Sub-25 bound bites. That diagnosis explains the whole table and is the best product of the session.
2. **`slack_horizon_at_k_eq_P_forces_u_eq_U`** (`0 sorryAx`, `[propext, Quot.sound]`) is a genuine sharpness statement: two survivors at `k = P` would force the larger to be exactly `U`.
3. **The three DynaFlux connectors** are three named bridge failures, correctly scoped — worth keeping as `EC-DF-1..3`.

The open target is unchanged and is the review's point 4: the exact `P`-step update for `u_n = cell(T + r + nP, 1)`, with inputs separated into fixed-by-period / free / implied-by-orbit / genuinely-necessary.

---

## A8. Notation test — the three observables, verified against the 14 traces

**Definitions tested (relational form; see the Lean note below).**

```
CollapseWidth t0 P K W  := |refinePoolSteps 0 W L0| = 1  ∧  ∀ W' < W, 1 < |refinePoolSteps 0 W' L0|
Survivor      t0 P K s  := {s} = refinePoolSteps 0 W L0   at  CollapseWidth t0 P K W
DeficitU      t0 P K d  := d = U − u         where [t,u] is the last 2-element pool, u = max
DeficitS      t0 P K d  := d = U − survivor
```

**Result: 14/14 PASS** on every recorded quantity. `collapseWidth` coincides with the recorded `first_1_W` in all 14; the last pair matches in all 14; `u − j*` with `j* := collapseWidth − 1` matches in all 14.

| cfg | cw / exp | last pair / exp | u | survivor | u−j* / exp | U−u | U−surv |
|---|---|---|---|---|---|---|---|
| 54,3,4 | 2/2 | [57,60] | 60 | 60 | 59/59 | 3 | 3 |
| 54,3,8 | 3/3 | [60,75] | 75 | 60 | 73/73 | 0 | 15 |
| 54,3,16 | 8/8 | [63,90] | 90 | 90 | 83/83 | 9 | 9 |
| 54,4,4 | 3/3 | [54,66] | 66 | 66 | 64/64 | 0 | 0 |
| 54,4,8 | 5/5 | [66,74] | 74 | 66 | 70/70 | 8 | 16 |
| 54,5,4 | 7/7 | [59,69] | 69 | 59 | 63/63 | 0 | 10 |
| 54,5,8 | 7/7 | [59,69] | 69 | 59 | 63/63 | 20 | 30 |
| 54,6,8 | 5/5 | [66,96] | 96 | 66 | 92/92 | 0 | 30 |
| 54,7,8 | 8/8 | [75,89] | 89 | 75 | 82/82 | 14 | 28 |
| 54,8,8 | 6/6 | [86,110] | 110 | 86 | 105/105 | 0 | 24 |
| 54,10,8 | 5/5 | [74,104] | 104 | 104 | 100/100 | 20 | 20 |
| 54,12,8 | 4/4 | [66,102] | 102 | 66 | 99/99 | 36 | 72 |
| 60,3,8 | 3/3 | [60,75] | 75 | 60 | 73/73 | 6 | 21 |
| 75,5,8 | 5/5 | [85,95] | 95 | 85 | 91/91 | 15 | 25 |

### N1. The notation hazard: `deficit` is ambiguous, and the two readings disagree 10/14

`DeficitU` (via the larger of the last pair — the quantity the README recorded) and `DeficitS` (via the survivor) coincide in only **4 of 14** rows (1, 3, 4, 11) and differ in **10 of 14**, by as much as a factor of two (row 12: 36 vs 72).

Cause: the tie-break keeps the **true** class, and in the final pair the true element is usually the *smaller* time. So the recorded column `u − j*` tracks the pair's maximum, while the object that actually survives is often the other one. **Any theorem must name which element it is about.** `DeficitU` and `DeficitS` are different observables.

### N2. The correlation this exposes, and it is anti-recency

Counted across the 14:

- survivor = the **larger** of the last pair: **4/14** (rows 1, 3, 4, 11)
- survivor = the **smaller** of the last pair: **10/14**
- survivor = the pool's top element `U`: **1/14** (row 4 only)

So the refinement does not merely lack a recency bias — it has the opposite of one. H4's "single free phase" framing assumed the survivor is the recent candidate; the data says the survivor is the *earlier* of the final two about 71% of the time, and the pool's latest candidate in exactly one configuration out of fourteen.

> **SUPERSEDED 2026-11-03 by `CORRELATION_SCAN.md` §F4.** At n = 324 the claim above evaporates: survivor = larger of last pair **152/324 (46.9%)**, survivor = pool top `U` **62/324 (19.1%)** against a uniform prediction of **20.2%**. Both are indistinguishable from no bias. The 10/14 reading was small-sample noise (expected count 7/14 under 50/50; observed 4). Corrected statement: **the survivor's pool position carries no information at all** — neither recency nor anti-recency — so no positional statistic can serve as a proxy, and a survivor law must be stated on the seam bits.

### N3. Lean note: none of these can be a total `Nat` function

`collapseWidth` as `Nat` would need `∃ W, |refinePoolSteps 0 W L0| = 1`, which is **observed, not proved** — nothing in the module guarantees the pool ever collapses for arbitrary `(t0,P,K)`. `survivor` then needs the singleton, and `deficit` needs the explicit choice of element. So the honest Lean forms are the relational predicates above, with existence carried as a hypothesis. A `Nat.find`-style definition without that hypothesis would be `sorry` in disguise.

### N4. My own bug, third instance — logged as a pattern, not an incident

The first run of this test reported **14/14 FAIL**. Cause: I used `$U` for the pool top and `$u` for the pair maximum. PowerShell is case-insensitive, so they are the *same variable*: `$U - $u` evaluated to `0` in every row and the comparison failed. This is the **third** case-collision bug in this session (after `$T`/`$t` and `$W`/`$w`). The values themselves were right throughout; only the check was wrong.

That upgrades `EC-SIM-CASE` from an incident to a **pattern**: in PowerShell, any two variable names differing only by case are one variable. Distinct names before every run, no exceptions.

---

## A6. Independent replication — the README's 14 rows reproduce exactly

**Method.** PowerShell Rule 30 simulator, cone half-width `C = 160`, 142 rows, single seed `cell 0 p = (p = 0)`, flat `bool[]` indexed `t * (2C+1) + (c + C)`. Calibrated first against a value the module *proves*: `cell(14, −3) = True` (`cell_thirteenth_left_subdiag_closed_form_of_ge_three` at `t = 3`). Then `phaseAlignedPool t0 P K` and `refinePoolStep` replicated verbatim, including the `decide (#false ≤ #true)` tie-break.

**Result: 14/14 exact match** on `j*`, `first_1_W`, last surviving pair, and `u − j*`. Full sweep:

| t0 | P | K | U | j* | first_1_W | last pair | u − j* |
|---:|---:|---:|---:|---:|---:|:---|---:|
| 54 | 3 | 4 | 63 | 1 | 2 | [57,60] | 59 |
| 54 | 3 | 8 | 75 | 2 | 3 | [60,75] | 73 |
| 54 | 3 | 16 | 99 | 7 | 8 | [63,90] | 83 |
| 54 | 4 | 4 | 66 | 2 | 3 | [54,66] | 64 |
| 54 | 4 | 8 | 82 | 4 | 5 | [66,74] | 70 |
| 54 | 5 | 4 | 69 | 6 | 7 | [59,69] | 63 |
| 54 | 5 | 8 | 89 | 6 | 7 | [59,69] | 63 |
| 54 | 6 | 8 | 96 | 4 | 5 | [66,96] | 92 |
| 54 | 7 | 8 | 103 | 7 | 8 | [75,89] | 82 |
| 54 | 8 | 8 | 110 | 5 | 6 | [86,110] | 105 |
| 54 | 10 | 8 | 124 | 4 | 5 | [74,104] | 100 |
| 54 | 12 | 8 | 138 | 3 | 4 | [66,102] | 99 |
| 60 | 3 | 8 | 81 | 2 | 3 | [60,75] | 73 |
| 75 | 5 | 8 | 110 | 4 | 5 | [85,95] | 91 |

**Correction to my own record.** I reported mid-session that "row 2 does not match" and that the README's table might be wrong. That was **my** bug, twice over, and I want it on file:

1. PowerShell is case-insensitive: `$T`/`$t` and `$W`/`$w` are the *same* variable. The grid-build loop `for($t=0; $t -lt $T; $t++)` therefore evaluated `$t -lt $t` and ran **zero** iterations, leaving only the seed cell. Every bit read `false`.
2. After fixing that, the second trace used `$ROWS = 72` while `U = 75`. Candidates with `t > 72` read past the array end, returned `$null`, and were treated as `false` — biasing the trace toward the false class. Row 1 (`U = 63 < 72`) was unaffected, which is exactly why it matched while row 2 did not.

With `C = 160`, `ROWS = 142` the table reproduces in full. **The agent's data was right; my A2 criticism was aimed at the interpretation ("maximally chaotic"), not the numbers.**

---

## A7. Four correlations the statements do not capture

This is the part worth keeping. The 14 rows contain structure that no theorem in the module is shaped to express.

### C1. The horizon is decoration

`first_1_W ∈ [2, 8]`; the horizon `U − 25 ∈ [38, 113]`. The pool is a **singleton 30 to 105 columns before** any theorem that mentions `U − 25` fires. Every pool theorem in the module is parameterised by the horizon and describes a phenomenon that is 2–8 columns wide.

### C2. The collapse is near-optimal, so this measures the seam, not chaos

Excess over the pigeonhole floor `⌈log₂ K⌉`:

| `K` | `⌈log₂ K⌉` | observed `first_1_W` | excess |
|---:|---:|---|---|
| 4 | 2 | 2, 3, 7 | 0–5 |
| 8 | 3 | 3, 4, 5, 5, 5, 6, 7, 8 | 0–5 |
| 16 | 4 | 8 | 4 |

Never more than `⌈log₂ K⌉ + 5` columns, never past 8. The refinement is extracting close to the maximum information per column — a property of the seam bits, requiring no chaos hypothesis.

### C3. There is no recency bias — the top candidate survives in only 5 of 14

`u = U` in rows 2, 4, 6, 8, 10 — **5/14**. The deficit `U − u` ranges over `0 … 36`. The module has **no statement at all** about *which* candidate survives, and `slack_horizon_at_k_eq_P_forces_u_eq_U` is vacuous here because only one candidate survives.

Row 1 is the clean example: `L0 = [54,57,60,63]`, the survivor is **60** — the third of four, not the most recent. So any bench entry built on "survival favours recent candidates" is wrong about two-thirds of the time.

### C4. `j*` is not bounded by `P`, so the `k = P` regime is not privileged

`j* = 7` at `P = 3` (row 3); `j* = 6` at `P = 5` (rows 6, 7). The slack horizon at `k = P` is `W = U − 25 − P`, which is 30–110 columns past the collapse in every row. So `k = P` is not a distinguished width — the phenomenon lives at `W ∈ [2, 8]` regardless of `P`.

### Why these fall through the net

The module has no definition of the three quantities the data is about:

1. **collapse width** — the least `W` with `|refinePoolSteps 0 W L0| = 1`;
2. **the survivor** — the unique element, as a function of `(t0, P, K)`;
3. **the deficit** `U − u` at the last split.

Without those three, the observation has nowhere to live in Lean. That is the actual gap, and it is a *vocabulary* gap before it is a theorem gap — which is exactly the kind of thing worth logging as a connector rather than trying to force into a statement it does not fit.
