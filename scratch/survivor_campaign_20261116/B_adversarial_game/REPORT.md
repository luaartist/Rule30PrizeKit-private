# Approach B Report: Adversarial Combinatorial Search on `GapForces3A`

**Working directory:** `C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\survivor_campaign_20261116\B_adversarial_game\`  
**Baseline extended:** [probe_gap_game_value.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/data/probe_gap_game_value.py), [gap_game_spans_40.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/data/gap_game_spans_40.json), [FACT_SHEET.md](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/FACT_SHEET.md)

---

## 1. Engine Validation & Baseline Reproduction

- **Incremental anti-diagonal engine ([lib.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/lib.py)) vs. direct packed `recon` ([validate_engine.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/validate_engine.py), [validate_engine.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/validate_engine.json)):**  
  Across 15 runs (3 replicates × 5 regimes: `actual`, `g35`, `g345`, `ge2`, `free`), **44,925** row-1 depths compared with **0 mismatches** (`all_prune_ok: true`).
- **40-start baseline reproduction ([repro40_g35_actual.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/repro40_g35_actual.json)):**  
  Exact 40/40 per-start span match with [gap_game_spans_40.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/data/gap_game_spans_40.json) (`max_span = 98`, `mean_span = 20.1`, all 40 exhausted; verified in [verify_and_summarize.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/verify_and_summarize.py)).
- **Independent multi-path verification ([independent_verify_c1_c6.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/independent_verify_c1_c6.py), [verify_and_export.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/verify_and_export.py)):**  
  All 6 exact periodic/eventually-periodic counterexamples `C1..C6` (plus the 2 extra cyclic rotations of `C1`) were independently re-verified from raw `recon` (`K = 0..5000`) and exact finite-state column-pair cycle `(W_k, W_{k+1})` (`0` mismatches across all paths). All beam and `GV`-guided records were likewise verified against direct packed `recon` (`match: true`, `gaps_in_law: true`).

---

## 2. Candidates Status

### Candidate 1: `GapForces3A` (Consecutive Blacks of `v` at Distance `{3,5}` from Some `S`, plus `d = alt(!v)`) — **UNRESOLVED**

- **Precise statement:** Does every `v : Nat → Bool` whose consecutive black cells from some index `S` are spaced by `3` or `5`, paired with `d(2s) = true`, `d(2s+1) = !v(s)`, force infinitely many `K` with `(recon d (K+1) 1, recon d (K+2) 1, recon d (K+3) 1) = (false, true, false)`?
- **Exact finite statements established:**
  1. **Actual `u_empty` starts ([game_g35_actual_all.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_actual_all.json)):** Every black cell `b ∈ [146, 19990]` of `u_empty` (**4,241 / 4,241 starts**) has a **completely exhausted** finite `{3,5}` game tree (`max_span = 217` at `b = 14441`, `mean_span = 19.50`, `p99 = 105`, `max_nodes = 410`).
  2. **Random `{3,5}`-gap histories across frequencies ([game_g35_rand_p0.05.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.05.json)–[p0.95](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.95.json), [extend_laws.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extend_laws.json)):** Across 10 regimes (`p3 ∈ {0.0, 0.05, 0.16, 0.3, 0.5, 0.7, 0.85, 0.95, 1.0}` for `b ∈ [146, 12000]`, plus deep `p3 = 0.16` for `b ∈ [15000, 35000]`), **16,500 / 16,500 starts** exhaust completely (`max_span = 213`, `mean_span ∈ [15.40, 19.79]`).
  3. **Full-history adversary from `s = 147` (`u[:147]` fixed):**
     - Top beam `W = 500` to `SMAX = 10000` (depth `19,999`, [beam_g35_W500_S10000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_W500_S10000.json)): `max_span = 339` (`6979..7317`), flat across all twenty 1,000-depth buckets (`[187, 339]`).
     - Diverse beam `W = 200` to `SMAX = 10000` (depth `19,999`, [beam_g35_w200_s10000_div.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_w200_s10000_div.json)): `max_span = 284` (`1562..1845`), flat across all twenty 1,000-depth start buckets (`[136, 284]`).
     - Diverse beam `W = 600` to `SMAX = 5000` ([beam_g35_w600_s5000_div.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_w600_s5000_div.json)): `max_span = 255`; `W = 800, SMAX = 5000` ([beam_g35_diverse_W800_S5000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_diverse_W800_S5000.json)): `max_span = 262`; `W = 1500, SMAX = 3000` ([beam_g35_W1500_S3000_s2.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_W1500_S3000_s2.json)): `max_span = 297`.
     - Exact game-value gradient beam `W = 60, NGEN = 1000` ([adv_gv_g35_w60_n1000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/adv_gv_g35_w60_n1000.json)): advancing 2 blacks/gen to `b = 7,914` (`Kstart ≈ 15,835`, ~200,000 exact DFS evaluations), **0 non-exhausted trees** (`any_non_exhausted = False` in all 1,000 gens), overall `best_gv = 328` (at `b = 6870`, `Kstart = 13747`, `nodes = 457`), flat across all sixteen 500-`b` buckets (`[176, 328]`).
  4. **Branching criticality ([crit_g35.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/crit_g35.json), [crit_g35_deep2000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/crit_g35_deep2000.json)):** Over 2,000 starts and 90 `s`-levels, **1,999 / 2,000** trees go extinct within 87 levels (`surv_prob_end = 0.0005`, `alive_mean_end = 0.002`), empirical branching factor per depth **`0.9634–0.9660 < 1`** (strictly subcritical).
  5. **Periodic, eventually-periodic, and low-complexity `{3,5}` scans ([periodic_scan_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/periodic_scan_results.json), [extra_periodic_and_sturmian.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extra_periodic_and_sturmian.json), [scan_periodic_deep.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/scan_periodic_deep.json), [ev_periodic_more.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/ev_periodic_more.json)):**  
     Zero avoiders across all 2,538 Lyndon words of gap-length `1..14` (`747` len `≤ 12` to `K=6000` pure and after `u[:147]`; `1,791` len `13..14` to `K=3000`), necklaces up to `M = 34` (unfiltered `M ≤ 14`), 480 random periodic words (`len 14..30`), prefixes up to length 14 into `{3}`, `{5}`, and `{3,5}` 8-periodic tails, and 5 deterministic aperiodic `{3,5}` words (Fibonacci, Thue-Morse, period-doubling, Sturmian `1/φ` and `0.16`, to `K = 20000`).
- **Exact obstacle:** Finite game-tree exhaustion on sampled/searched histories and finite-width beams cannot exclude an unvisited rare anti-diagonal state `(D_{n-1}, D_n)` at arbitrary depth `n` whose `{3,5}` subtree stays `010`-free forever.

### Candidate 2: `SkeletonOnlyForces3A` (Unrestricted `v`) — **COUNTEREXAMPLE** (exact; independently re-verified)

- **`C1` / `C2` ([counterexamples_verified.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/counterexamples_verified.json), [candidates_for_A.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/candidates_for_A.json)):** Purely periodic `v = (0111)^∞` (`T0 = 0, P = 8`, `d = (11101010)^∞`, gaps in `{1,2}`) and its rotation `v = (1011)^∞` (`d = (10111110)^∞`) enter a 7-depth column-pair cycle at `k0 = 9, k1 = 16` (`row1` cycles `1100001` and `1011111`) with **zero `010` occurrences at any `K ≥ 0`** (`K_avoid = 0`, verified to `K = 5000`). The other two rotations `(1110)^∞` (gap word `[1,1,2]`) and `(1101)^∞` avoid `010` for all `K ≥ 8` and `K ≥ 1`, respectively.
- **Non-periodic adaptive construction (`FrontierSelectability.limitFree`, [skeleton_avoid_check.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/skeleton_avoid_check.json)):** Choosing `v(s)` so `row1[2s+1] = (!row1[2s-1]) && row1[2s]` avoids `010` from **any** prefix (`seed=0`, `seed=1`, `u_empty[:147]`, `u_empty[:500]`, verified to `K = 2999`; `>70%` of its gaps lie in `{1, 2}`).

### Candidate 3: `v(s)=1 ⇒ v(s+1)=0`, `black_then_ge2_whites` (`ge2`), `gaps23`, `gaps235`, `gaps34`, `gaps45`, `gaps345`, `gaps346`, `gaps456`, `gaps3456` — **COUNTEREXAMPLE** (exact; independently re-verified)

Four explicit eventually-periodic `v` sequences all collapse onto the **exact same 7-depth `010`-free `row1` cycle `1111001`** (`state_period_L = 14`, verified 0 mismatches across FSM cycle, anti-diagonal recurrence, and raw packed `recon` to `K = 5000`):

- **`C3`: `v = 100(10)^∞`** (`T0 = 6, P = 4`, `k0 = 11, k1 = 25`, `all_010_K = [3, 7]`, **`K_avoid = 8`**): gaps from `S = 0` are `3, 2, 2, 2, ... ∈ {2, 3}`. **Refutes** `v(s)=1 ⇒ v(s+1)=0` (the hypothesis of `recon_4_odd_false_of_gaps`), `gaps23`, and `gaps235` from `S = 0`.
- **`C4`: `v = 1000000(1000)^∞`** (`T0 = 14, P = 8`, `k0 = 19, k1 = 33`, `all_010_K = [3, 5, 7, 9, 11, 15]`, **`K_avoid = 16`**): gaps from `S = 0` are `7, 4, 4, 4, ... ∈ {4, 7}`. **Refutes** `black_then_ge2_whites` (`gaps ≥ 3`) from `S = 0`.
- **`C5`: `v = 00100(1000)^∞`** (`T0 = 10, P = 8`, `k0 = 12, k1 = 26`, `all_010_K = [1, 4, 8]`, **`K_avoid = 9`**): first black at `S = 2`, gaps from `S = 2` are `3, 4, 4, 4, ... ∈ {3, 4}`. **Refutes** `gaps34`, `gaps345`, `gaps346`, and `gaps3456` from `S = 2` (as well as `black_then_ge2_whites` from `S = 0`).
- **`C6`: `v = 0010000(1000)^∞`** (`T0 = 14, P = 8`, `k0 = 19, k1 = 33`, `all_010_K = [1, 4, 11, 15]`, **`K_avoid = 16`**): first black at `S = 2`, gaps from `S = 2` are `5, 4, 4, 4, ... ∈ {4, 5}`. **Refutes** `gaps45`, `gaps456`, and `gaps345` from `S = 2`.

*(Critical insight: `gaps34`, `gaps45`, and `gaps456` are **subcritical** and die 200/200 times on actual `u_empty` starts, yet still admit exact eventually-periodic counterexamples `C5`/`C6` via a custom prefix `S = 2` that enters the `(1000)^∞` attractor!)*

### Candidate 4: Remaining Ablation Laws Excluding `{1, 2, 4}` (`gaps357`, `gaps3579`, `gaps356`, `gaps36`, `gaps37`, `gaps38`, `gaps57`, `odd_ge3`) and `gaps246` — **UNRESOLVED**

- **Subcritical (`m < 1`, 200/200 actual starts die):** `gaps57` (`max=68`), `gaps37` (`70`), `gaps36` (`100`), `gaps38` (`101`), `gaps357` (`404`; beam `478`), `gaps356` (`452`; `alive_r=0.9933`), `gaps3579` (`737`; `alive_r=0.9942`; beam `2,636` before resetting).
- **Supercritical (`m > 1`):** `odd_ge3` (`{3,5,7,9,...}`, `44/200` hit `2000`, `alive_r=1.0106`, unbroken `5,692`-depth beam run `308..5999`) and `gaps246` (`83/200` hit `2000`, `alive_r=1.0212`; note `{2,4,6}` contains the gap-`2` and gap-`4` tails of `C3`/`C4`, though `C3..C6` themselves used a `3/5/7` first gap).
- **Exact obstacle:** Neither periodic attractors without `{1,2,4}` nor finite-state proofs for `odd_ge3` / uniform bounds for subcritical laws have been established.

---

## 3. Hypotheses Eliminated & Structural Findings

1. **Eliminated: `SkeletonOnlyForces3A`** (`C1`, `C2`, `limitFree`).
2. **Eliminated: `v(s)=1 ⇒ v(s+1)=0` (`recon_4_odd_false_of_gaps`) forces 3A** (`C3`: `100(10)^∞`, `K_avoid = 8`).
3. **Eliminated: `black_then_ge2_whites` (`gaps ≥ 3`) forces 3A** (`C4`: `1000000(1000)^∞`, `K_avoid = 16`).
4. **Eliminated: Every law allowing `{3,4}`, `{4,5}`, `{2,3}`, `{3,4,5}`, `{2,3,5}`, `{3,4,6}`, `{4,5,6}`, or `{3,4,5,6}` from `S ≤ 2` forces 3A** (`C3, C5, C6`).
5. **Eliminated: "Odd-gap parity alone keeps game trees subcritical"** (`odd_ge3` has `alive_per_depth = 1.0116 > 1` and sustains a `5,692`-depth unbroken beam run).
6. **Eliminated: "Subcriticality on random/actual starts suffices to imply `GapForces3A`"** (`gaps34`, `gaps45`, `gaps456` all have `m < 1` and 200/200 dead actual starts, yet `C5` and `C6` refute them from `S = 2`! Thus proving `GapForces3A` requires ruling out *custom prefix + periodic/aperiodic `{3,5}` attractors*, not merely showing average-case subcriticality).
7. **Branching-threshold law identified:** Across all measured gap sets `G`, local tree growth `alive_per_depth` matches **`w_G · ρ_{010}`**, where `w_G = √γ_G` (`∑_{g∈G} γ_G^{-g} = 1`) and `ρ_{010} = λ_{010}/2 ≈ 0.87744` (`λ_{010} ≈ 1.75488`, positive root of `x³ - 2x² + x - 1 = 0`). In `{3,5}`, `1.0926 × 0.8774 = 0.9587 < 1` (measured `0.964–0.966`); `odd_ge3` and `gaps345` share `γ = 1.324718` (`w_G = 1.1510`), giving `1.0099 > 1` (measured `1.011–1.013`).

---

## 4. Full Results Tables (Saved in [summary_tables.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/summary_tables.json))

### Table A — Exhaustive `{3,5}` Game Trees Across Starts and Frequencies
*(All 20,741 distinct starts—plus the 40-start baseline subset reproduction, 20,781 runs total—exhaust 100%; 0 cap hits.)*

| Source | `b` range | Starts | Exhausted | Mean | p50 | p90 | p95 | p99 | Max | Max nodes | JSON |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `actual` (40 baseline) | 300–6000 | 40 | 40 | 20.10 | 16 | 43 | 60 | 98 | 98 | 107 | [repro40_g35_actual.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/repro40_g35_actual.json) |
| `actual` (all blacks) | 146–19990 | 4241 | 4241 | 19.50 | 12 | 47 | 63 | 105 | **217** | 410 | [game_g35_actual_all.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_actual_all.json) |
| `rand:0.0_all5` | 146–12000 | 1000 | 1000 | 15.40 | 8 | 35 | — | — | 208 | 444 | [extend_laws.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extend_laws.json) |
| `rand:0.05` | 146–12000 | 2000 | 2000 | 19.79 | 12 | 46 | 65 | 120 | 213 | 342 | [game_g35_rand_p0.05.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.05.json) |
| `rand:0.16` | 146–12000 | 2000 | 2000 | 18.90 | 12 | 45 | 60 | 97 | 154 | 285 | [game_g35_rand_p0.16.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.16.json) |
| `rand:0.16_deep` | 15000–35000 | 500 | 500 | 18.46 | 12 | 41 | — | — | 173 | 258 | [extend_laws.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extend_laws.json) |
| `rand:0.3` | 146–12000 | 2000 | 2000 | 19.65 | 12 | 47 | 63 | 101 | 141 | 234 | [game_g35_rand_p0.3.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.3.json) |
| `rand:0.5` | 146–12000 | 2000 | 2000 | 18.89 | 11 | 45 | 63 | 105 | 153 | 276 | [game_g35_rand_p0.5.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.5.json) |
| `rand:0.7` | 146–12000 | 2000 | 2000 | 19.37 | 12 | 47 | 62 | 100 | 157 | 390 | [game_g35_rand_p0.7.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.7.json) |
| `rand:0.85` | 146–12000 | 2000 | 2000 | 18.68 | 12 | 45 | 59 | 89 | 170 | 225 | [game_g35_rand_p0.85.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.85.json) |
| `rand:0.95` | 146–12000 | 2000 | 2000 | 19.58 | 13 | 44 | 59 | 99 | 180 | 413 | [game_g35_rand_p0.95.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/game_g35_rand_p0.95.json) |
| `rand:1.0_all3` | 146–12000 | 1000 | 1000 | 17.72 | 9 | 42 | — | — | 146 | 274 | [extend_laws.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extend_laws.json) |

### Table B — Full-History `{3,5}` Span vs. Depth (Stationary Bounded Plateau)

- **B1. Top beam `W=500, SMAX=10000` (max `339` at `6979..7317`, [beam_g35_W500_S10000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_W500_S10000.json)), best by 1k end-depth bucket:**  
  `0k:211, 1k:237, 2k:203, 3k:307, 4k:205, 5k:187, 6k:235, 7k:339, 8k:211, 9k:243, 10k:239, 11k:255, 12k:257, 13k:213, 14k:273, 15k:197, 16k:213, 17k:211, 18k:241, 19k:221`.
- **B2. Diverse beam `W=200, SMAX=10000` (max `284` at `1562..1845`, [beam_g35_w200_s10000_div.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/beam_g35_w200_s10000_div.json)), best by 1k start-depth bucket:**  
  `0k:243, 1k:284, 2k:225, 3k:214, 4k:182, 5k:147, 6k:162, 7k:181, 8k:167, 9k:216, 10k:213, 11k:180, 12k:201, 13k:232, 14k:193, 15k:202, 16k:136, 17k:229, 18k:184, 19k:179`.
- **B3. Exact Game-Value Gradient Beam `W=60, NGEN=1000` (`b` to `7,914`, 0 non-exhausted trees, [adv_gv_g35_w60_n1000.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/adv_gv_g35_w60_n1000.json)), best `GV` by 500-`b` bucket:**  
  `0:204, 500:197, 1000:224, 1500:267, 2000:208, 2500:234, 3000:224, 3500:205, 4000:253, 4500:185, 5000:217, 5500:176, 6000:264, 6500:328 (b=6870), 7000:189, 7500:194`.

### Table C — Per-Law Ablation (200 Actual Starts `span_cap=2000`, Criticality, Beam, Exact Counterexamples)

| Law | Exhausted / 200 | Cap=2000 hits | Game mean | Game max (exh max) | `alive_per_depth` | Full-history beam max (`SMAX`) | Exact Counterexample |
|---|---:|---:|---:|---:|---:|---|---|
| `gaps57` | 200 | 0 | 12.87 | 68 (68) | `0.00` (120/120 ext) | — | — |
| `gaps37` | 200 | 0 | 15.02 | 70 (70) | `0.00` (120/120 ext) | — | — |
| `gaps45` | 200 | 0 | 15.19 | 138 (138) | — | — | **`C6` (`S=2`)** |
| `gaps38` | 200 | 0 | 15.28 | 101 (101) | `0.00` (120/120 ext) | — | — |
| `gaps36` | 200 | 0 | 16.50 | 100 (100) | `0.00` (120/120 ext) | — | — |
| `gaps35` | *(4241/4241)* | 0 | 19.50 | 217 (217) | **0.9660** (`20-50`) | **339** (`W=500, SMAX=10000`) | — |
| `gaps34` | 200 | 0 | 21.12 | 183 (183) | 0.9774 | — | **`C5` (`S=2`)** |
| `gaps25` | 200 | 0 | 23.61 | 168 (168) | 0.9724 | — | — |
| `gaps456` | 200 | 0 | 30.93 | 260 (260) | 0.9840–0.9884 | — | **`C6` (`S=2`)** |
| `gaps357` | 200 | 0 | 35.55 | 404 (404) | 0.9882–0.9903 | **478** (`SMAX=3000`) | — |
| `gaps356` | 200 | 0 | 38.97 | 452 (452) | 0.9933 | — | — |
| `gaps3579` | 200 | 0 | 66.72 | 737 (737) | 0.9942 (`30-60: 0.9972`) | **2,636** (`SMAX=3000`) | — |
| `gaps346` | 189 | 11 | 182.62 | 2001 (1641) | 1.0034 | — | **`C5` (`S=2`)** |
| `gaps23` | 156 | 44 | 465.06 | 2001 (276) | 1.0090 | **2,711** (`SMAX=1500`) | **`C3` (`S=0`)** |
| `odd_ge3` | 156 | 44 | 463.15 | 2001 (252) | 1.0106 (`30-60: 1.0116`) | **5,692** (`SMAX=3000`) | — |
| `gaps345` | 161 | 39 | 419.31 | 2001 (292) | 1.0122–1.0128 | **9,689** (`SMAX=5000`) | **`C5, C6` (`S=2`)** |
| `gaps246` | 117 | 83 | 843.89 | 2001 (130) | 1.0212 | — | — |
| `gaps3456` | 102 | 98 | 990.83 | 2001 (140) | — | — | **`C5, C6` (`S=2`)** |
| `gaps235` | 76 | 124 | 1246.94 | 2001 (109) | 1.0487–1.0496 | **5,711** (`SMAX=3000`) | **`C3` (`S=0`)** |
| `black_then_ge2_whites` | 62 | 138 | 1385.11 | 2001 (95) | 1.0620–1.0628 | **9,711** (`SMAX=5000`) | **`C4` (`S=0`)** |
| `skeleton_only_free` | 0 | 200 | 2001.00 | 2001 (—) | — | `∞` | **`C1, C2` (`S=0`), `limitFree`** |

---

## 5. What the Next Round Should Do Differently

1. **Pivot from sampling starts to ruling out custom-prefix periodic/aperiodic `{3,5}` attractors (and proving `GapForces3A`):**  
   `C5` (`gaps34`) and `C6` (`gaps45`, `gaps456`) prove that even **subcritical** laws (`m < 1`, 200/200 dead actual starts) can still fail via a small custom prefix (`S=2`) landing on a low-period attractor like `(1000)^∞` (`row1` cycle `1111001`). Thus average-case subcriticality is insufficient. Next round should:
   - Use Approach A's exact finite-state / SAT / algebraic machinery to determine whether **any** `v` with `{3,5}`-gap tail (with arbitrary `T0` prefix!) can enter an `L`-periodic `010`-free `row1` cycle (like `1111001`), AND
   - Analyze sliding-window quotient abstractions of `(D_{n-1}, D_n)` (universal over **all** reachable diagonal states, not just actual/random prefixes) to establish an exact bounded `Δ` for `GapForces3A`.
2. **Note on [criticality.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/criticality.py):** In [crit_g35.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/crit_g35.json)–[crit_ge2.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/crit_ge2.json), `words_mean` skipped updating after tree extinction; [criticality_ext.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/criticality_ext.py) and [extend_laws.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/extend_laws.py) fixed this (`words_per_depth = 1.0925` for `g35`, matching `√1.19386 = 1.09264`).
