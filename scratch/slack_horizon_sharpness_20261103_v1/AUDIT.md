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
