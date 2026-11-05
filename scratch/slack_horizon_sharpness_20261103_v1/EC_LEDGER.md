# Error-connector ledger — additive, 2026-11-03

Append-only. Existing entries are cross-referenced, not restated. New entries are marked **NEW**. Nothing here is imported by the module; this is an L1 record.

| ID | Assumption probed | Where it breaks | Status |
|---|---|---|---|
| `EC-DF-1` | a DynaFlux-derived number can parametrise the survivor bound | `slack_horizon_pair_bound` is already `∀ k`; substituting a computed `k` is a specialisation and adds nothing | logged, closed (README Part 1) |
| `EC-DF-2` | DynaFlux's error-history term models the Rule 30 seam memory | sign flip: DynaFlux contracts (`×0.524`), Rule 30's required window grows (`1 + n·P`) | logged, closed (README Part 1) |
| `EC-DF-3` | a periodic scalar driver can trigger Jen | Jen needs an adjacent periodic **column**; a scalar driver gives periodicity of itself only | logged, closed (README Part 1) |
| `EC-POOL-DIRECTION` | refining outward from column −1 reaches the width where the Sub-25 law bites | confirmed by `bandAgree_eval_subdiag_eq`: a band only constrains `[u−W, u)`; refinement walks away from it | logged, **correct** — best diagnosis of the session |
| `EC-INWARD-BRIDGE` | the moving-frame signature `cell(t, −t+d)` can be bridged to fixed-column agreement | the bridge is `bandAgree_synchronizes_subdiag_pair_forever` (33g) / `not_bandAgree_of_subdiag_pair_discrepancy` (33h); their exponential width condition is unsatisfiable under `W ≤ P−1` by `no_sync_window_within_period` (35cz) and `seam_band_cannot_trigger_synchronization` (35da) | logged, **pre-emptively refuted by an existing theorem** |
| **`EC-HORIZON-DECORATION`** | the pool theorems' horizon `U − 25` is where the behaviour lives | collapse occurs at `first_1_W ∈ [2, 8]` while `U − 25 ∈ [38, 113]`; the pool is a singleton 30–105 columns early. Also `j*` is not bounded by `P` (`j* = 7` at `P = 3`), so the `k = P` slack regime is not privileged either | **NEW** — logged, open as vocabulary |
| **`EC-RECENCY`** | survival favours the most recent candidate (so a survivor law could key on `U`) | the top candidate `U` survives in only **5/14** configurations; deficit `U − u` ranges `0…36`; row 1's survivor is `60`, the third of four. `slack_horizon_at_k_eq_P_forces_u_eq_U` is vacuous because only one candidate survives | **NEW** — logged, heuristic **refuted** |
| **`EC-VOCABULARY-GAP`** | the module can state what the data shows | the module defines none of: *collapse width* (`least W, \|refinePoolSteps 0 W L0\| = 1`), *the survivor* (as a function of `(t0,P,K)`), *the deficit* `U − u`. Observations therefore have nowhere to live | **NEW** — logged; this is the actual gap |
| **`EC-SIM-CASE`** | a simulation disagreement indicates a defect in the other party's data | PowerShell is case-insensitive: `$T`/`$t`, `$W`/`$w` are the same variable, so a grid loop can silently run zero times; and reading past an array end returns `$null` which compares as `false`. Both produced a false accusation against a correct table | **NEW** — tooling connector, logged so it is not repeated |

## Why `EC-HORIZON-DECORATION` and `EC-RECENCY` are separate from `EC-POOL-DIRECTION`

`EC-POOL-DIRECTION` says *why* the refinement dies early: it walks away from where the rigidity law lives. `EC-HORIZON-DECORATION` says something different — that the theorems' **parameter** is not the phenomenon's **scale**. And `EC-RECENCY` refutes a heuristic that never had a theorem behind it but was silently driving the H4 framing. Three distinct failures: direction, scale, identity.

## Kill criteria

- **`EC-HORIZON-DECORATION`**: any pool theorem must state its width relative to the collapse width, not to `U − 25`. If it cannot, it is not about the real orbit.
- **`EC-RECENCY`**: no bench entry may assume survival favours recent candidates. A survivor law must key on the seam bits `cell(·, −1), cell(·, −2), …`, not on pool position.
- **`EC-VOCABULARY-GAP`**: before proposing another survivor theorem, define the three missing quantities. A theorem about an undefined object is a wish.
- **`EC-SIM-CASE`**: any simulation claim must first reproduce a value the module **proves** (`cell(14,−3)=True` is the current calibration), with distinct variable names and array bounds checked.

---

## Added after the uniform-baseline deviation test (2026-11-03) — `DEVIATION_TEST.md`

Two more connectors. Both were mine, both would have shipped as findings, and neither was a coding bug — they were *analysis* bugs.

| ID | Assumption probed | Where it breaks | Status |
|---|---|---|---|
| **`EC-BASELINE-MISMATCH`** | a "uniform baseline" can be compared using continuous formulae | the survivor rank is **discrete** on `K` points. Using `n/10` as the bin baseline produced a phantom U-shape (extremes "2.6× over", actually 1.19× and 0.92×); using `1/√12` as the sd baseline produced phantom over-dispersion (0.3737 "vs 0.2887", actual 0.3650). Two phantoms from one mistake | **NEW** — logged. Discrete distributions get discrete baselines, computed per configuration |
| **`EC-ALIAS-COLLISION`** | any function name can be defined | `Measure` is a built-in alias for `Measure-Object`, and **aliases outrank functions** in PowerShell command resolution — so `function Measure` was silently never called and the probe reported 0 configurations | **NEW** — logged. Check `Get-Alias` before naming a function |

Also recorded: `Measure-Object -StandardDeviation` is PowerShell 7+ and this host is 5.1; replaced with manual variance accumulation.

### What these two cost

Together they generated two false findings that read as interesting deviations: "boundary-seeking survivor position" and "over-dispersed rank distribution". Both collapsed once the baseline was discrete. **The rule: before reporting a deviation, compute the baseline by the same discrete procedure that generated the data** — enumerate the `K` admissible ranks per configuration, weight each by `1/K`, and sum.

### And the deviation that survived

`mean r` grouped by `t0` swings from **0.3003 (`t0=60`) to 0.6067 (`t0=54`)**, while grouping by `P` stays inside 0.42–0.52. Independence cannot be assumed — all 324 configurations come from one diagram — so this is a target, not a result. But it is the right kind of target: it says survivor position tracks **absolute time**, which is what "decided by the seam bits" predicts and what "decided by pool geometry" forbids.

---

## Added after the external cross-run (2026-11-03) — `README.md` addendum

| ID | Assumption probed | Where it breaks | Status |
|---|---|---|---|
| **`EC-TIE-OPERATOR`** | the survivor is an object of Rule 30 | flipping the tie rule (keep FALSE instead of TRUE on `#F = #T`) changes the survivor in **14/14 rows** — 60→54, 90→63, 66→74, 59→84, 104→74, … Verified independently here on the calibrated grid. The survivor is an invariant of `refinePoolStep`'s tie-break, not of the automaton | **NEW, VERIFIED** — kills any survivor law that does not name its convention, and any claim that the survivor is a Rule-30 invariant |
| **`EC-RANGE-ARTIFACT`** | growth of `deficitS_idx` with `K` / `splits` / width is structure | `deficitS_idx ∈ [0, K−1]` **by construction**. On 1,228 configurations raw Spearman `+0.541` (K), `+0.503` (splits), `+0.370` (width), all `p = 0.0005` → normalised `−0.013`, `+0.001`, `+0.009`. Within fixed `K`, all twelve correlations have `\|ρ\| ≤ 0.054` | **NEW** — kills any raw-deficit trend read as a law |
| **`EC-CROSS-RUN`** | an external result can be adopted on presentation | conditions for adoption: independent implementation, full calibration before analysis, byte-identical reruns, SHA-256 on outputs, and **independent re-verification of the single headline claim in-repo**. All six met this time; the headline (tie-flip 14/14) was re-derived here | **NEW** — the adoption protocol |
| `EC-RECENCY` — final form | (see above) | consistent with a uniform baseline in every aggregate tested; the surviving signal is `t0`-dependence, not position | retired as a positional claim |

### The iid null, which is the sharpest single result

Replacing the Rule 30 bits with fair coin flips leaves every observed correlation inside the 95 % null band (`p = 0.38 / 0.81 / 0.85` for K / P / splits) and puts **0/14** rows outside their own per-row band. So the pool refinement on the real orbit is statistically indistinguishable from the same refinement on iid bits. Whatever this machinery is measuring, it is not the automaton.

### Standing after this

- `collapseWidth ≤ 9` (`K ≤ 16`) — the one bounded observation. **Stands.**
- `splits ≥ ⌈log₂K⌉` — **counting only**, majority retention keeps `≥ ⌈n/2⌉`. Not a Rule 30 fact.
- Survivor position uniform — consistent (per-K χ² `p = 0.25 / 0.96 / 0.092`).
- K = 16 lean (mean index 6.77 vs 7.5) — `p = 0.092`, **below threshold**; needs a decorrelated rerun before use.

---

## Added after the notation test (2026-11-03) — `AUDIT.md` §A8

The three observables (`collapseWidth`, `survivor`, `deficit`) were tested against the 14 traces before any correlation hunting. Result: 14/14 exact on every recorded quantity. The test then produced one new connector and upgraded two existing ones.

| ID | Assumption probed | Where it breaks | Status |
|---|---|---|---|
| **`EC-DEFICIT-AMBIGUITY`** | "the deficit" is one observable | there are two: `DeficitU := U − (max of the last pair)` and `DeficitS := U − survivor`. They coincide in only **4/14** rows and differ in **10/14**, by up to 2× (row 12: 36 vs 72). Cause: the true-preferred tie-break means the survivor is usually the *smaller* time of the final pair | **NEW** — logged. Any statement must name which element it is about |
| `EC-RECENCY` — **RETIRED (both directions)** | survival favours recent candidates | the 14-row reading ("inverted, 10/14") did not survive replication. At **n = 324**: survivor = larger of last pair **152/324 (46.9 %)**; survivor = pool top `U` **62/324 (19.1 %)** vs uniform prediction **20.2 %** | **retired**: no positional bias at all. No positional statistic is admissible; a survivor law must be on seam bits. See `CORRELATION_SCAN.md` §F4 |
| `EC-SIM-CASE` — **upgraded to pattern, 4 instances** | a disagreement with recorded data indicates a defect in that data | four case-collision bugs in one session: `$T`/`$t`, `$W`/`$w`, `$U`/`$u`, and finally **hashtable keys** `U`/`u` (`Duplicate keys 'u' are not allowed in hash literals`). Two produced false results; one a false 14/14 FAIL against a correct table. PowerShell treats names differing only by case as one variable **and one key** | logged as **pattern**: spell names out, calibrate first |

### Kill criteria for the new entry

- **`EC-DEFICIT-AMBIGUITY`**: no statement may say "the deficit" without naming the element. `DeficitU` and `DeficitS` must be separate definitions, and any lemma must be stated for the one it actually needs.
- **`EC-RECENCY` (inverted form)**: a survivor law that keys on `U`, or on pool position, is contradicted by 13/14 rows. The survivor must be described by the seam bits at the candidate times.

### Notation verdict for Lean

None of the three can be a total `Nat` function. `collapseWidth` needs `∃ W, |refinePoolSteps 0 W L0| = 1`, which is **observed, not proved**; `survivor` needs the singleton; `deficit` needs the named element. The honest forms are the relational predicates in `AUDIT.md` §A8, with existence carried as an explicit hypothesis. A `Nat.find` definition without it would be a `sorry` wearing a disguise.
