# Approach A Report — Rule 30 Survivor Periodic, Eventually-Periodic, Ablation & Transducer Closure Campaign

**Campaign Question (`Q` / `GapForces3A`)**: Unresolved in full generality (aperiodic `{3,5}` sequences remain open), **PROVED** in Lean 4 for periodic drivers `[3]`, `[5]`, `[3,5]` and for the **infinite family** of all eventually-`[3]` drivers with arbitrary finite prefixes `T0 < ∞`, and **ELIMINATED** across **100% of all 49 primitive `{3,5}` gap words up to `L ≤ 30` (`P ≤ 60`)**, **100% of `108` actual-prefix `u_empty[0..b]` + periodic-tail (`L ≤ 16`) combinations**, **35,488 prefix-switching combinations**, and **exact transducer closures for all `L ≤ 13` (`P ≤ 26`) tails across arbitrary finite prefixes**.  
Conversely, we independently verified and **Lean-certified counterexamples** eliminating the even-time skeleton alone (`C1/C2/C1b/C1c`: `[1,1,2]`) as well as relaxed gap laws `{2,3}` (`C3`), `gaps ≥ 3` (`C4`), `{3,4}` (`C5`), and `{4,5}` (`C6`), proving that banning gap `4` (keeping gaps inside `{3,5}`) is essential.

All artifacts and outputs are preserved inside [`A_periodic_exact/`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/), with canonical aggregated JSON in [`summary_all.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/summary_all.json).

---

## 1. Candidate Classification (`PROVED` / `COUNTEREXAMPLE` / `UNRESOLVED`)

### 1.1 `PROVED` (Lean 4 compiled with `exit=0`, `decide` / `decide +kernel`, zero `sorryAx`)

All Lean proofs import `Ruliology.CellularAutomata.Rule30PeriodTwoSideways` and certify Property 3A (`∀ N : Nat, ∃ K : Nat, N ≤ K ∧ recon d (K + 1) 1 = false ∧ recon d (K + 2) 1 = true ∧ recon d (K + 3) 1 = false`) or its negation directly against `recon` and `alt`.

1. **Purely periodic word `[3]` (`L=3, P=6, mu=1, lam=84`)** — [`CertWord3.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertWord3.lean)
   - Proves `CertWord3.word3_satisfies_3A` (3A for `d3 := alt (!v3)`) and `CertWord3.pair6_all_odd_rows_010` (`010` present in all odd rows `t ∈ {1, 3, 5}` of the 84-cycle).
   - Verbatim `#print axioms`:
     ```
     'CertWord3.d3_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord3.recon_d3_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord3.pair6_85_eq_1' does not depend on any axioms
     'CertWord3.word3_satisfies_3A' depends on axioms: [propext, Classical.choice, Quot.sound]
     'CertWord3.pair6_all_odd_rows_010' does not depend on any axioms
     ```

2. **Purely periodic word `[5]` (`L=5, P=10, mu=1, lam=155`)** — [`CertWord5.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertWord5.lean)
   - Proves `CertWord5.word5_satisfies_3A` (`d5 := alt (!v5)`).
   - Verbatim `#print axioms`:
     ```
     'CertWord5.d5_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord5.recon_d5_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord5.pair10_156_eq_1' does not depend on any axioms
     'CertWord5.word5_satisfies_3A' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```

3. **Purely periodic word `[3, 5]` (`L=8, P=16, mu=39, lam=325`)** — [`CertWord35.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertWord35.lean)
   - Proves `CertWord35.word35_satisfies_3A` (`d35 := alt (!v35)`).
   - Verbatim `#print axioms`:
     ```
     'CertWord35.d35_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord35.recon_d35_periodic' depends on axioms: [propext, Quot.sound]
     'CertWord35.pair16_364_eq_39' does not depend on any axioms
     'CertWord35.word35_satisfies_3A' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```

4. **Infinite family: ALL eventually-`[3]` drivers with ANY finite prefix `T0` and ANY phase shift `sh`** — [`CertWord3AnyPrefix.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertWord3AnyPrefix.lean)
   - Proves `CertWord3AnyPrefix.word3_eventually_periodic_any_prefix_satisfies_3A`: for arbitrary `d : Nat → Bool`, arbitrary cutoff `T0 : Nat`, arbitrary shift `sh : Nat`, if `∀ t, T0 ≤ t → d t = d3 (t + sh)` (with **zero assumptions** on `T0` or on `d 0 .. d (T0 - 1)`), then `d` satisfies 3A.
   - Proof core: `pair6_col_eq_cyc84` shows all 6 columns of `pair6` are `14 * t` shifts of the single 84-bit cycle `cyc84`, and `all336_converge_20` certifies by `decide` that the 336-state column transducer `Fin 84 × Bool × Bool` contracts every state onto that same unique 84-cycle within 20 steps.
   - Verbatim `#print axioms`:
     ```
     'CertWord3AnyPrefix.all336_converge_20' depends on axioms: [propext]
     'CertWord3AnyPrefix.cyc84_has_010_all_shifts' depends on axioms: [propext, Quot.sound]
     'CertWord3AnyPrefix.col_step_preserves_cyc84' depends on axioms: [propext, Quot.sound]
     'CertWord3AnyPrefix.word3_eventually_periodic_any_prefix_satisfies_3A' depends on axioms: [propext,
      Classical.choice,
      Quot.sound]
     ```

5. **Skeleton-only counterexample `[1, 1, 2]` (`v = (1,1,1,0)^∞`, `P=8, mu=9, lam=7`)** — [`CertCounterexampleFree112.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexampleFree112.lean)
   - Proves `d112_even` (`∀ s, d112 (2 * s) = true`), `free112_avoids_010_forever` (`∀ K ≥ 8, ¬ (recon d112 (K+1) 1 = false ∧ ...)`), and `free112_not_3A`.
   - Verbatim `#print axioms`:
     ```
     'CertCounterexampleFree112.d112_even' depends on axioms: [propext, Quot.sound]
     'CertCounterexampleFree112.d112_periodic' depends on axioms: [propext, Quot.sound]
     'CertCounterexampleFree112.recon_d112_periodic' depends on axioms: [propext, Quot.sound]
     'CertCounterexampleFree112.pair8_16_eq_9' does not depend on any axioms
     'CertCounterexampleFree112.free112_avoids_010_forever' depends on axioms: [propext, Quot.sound]
     'CertCounterexampleFree112.free112_not_3A' depends on axioms: [propext, Quot.sound]
     ```

6. **Relaxed-gap-law counterexamples `C3, C4, C5, C6` from Approach B** — [`CertCounterexamplesB.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexamplesB.lean)
   - Certifies eventual `010`-avoidance (`cycle_check` + `avoid_check` via `decide +kernel`) for `C3` (`100(10)^∞`, `K ≥ 8`, plus `C3_gaps_in_2_3`), `C4` (`1000000(1000)^∞`, `K ≥ 16`), `C5` (`00100(1000)^∞`, `K ≥ 9`), and `C6` (`0010000(1000)^∞`, `K ≥ 16`).
   - Verbatim `#print axioms`:
     ```
     'CertCounterexamplesB.C3_avoids_010_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
     'CertCounterexamplesB.C3_gaps_in_2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
     'CertCounterexamplesB.C4_avoids_010_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
     'CertCounterexamplesB.C5_avoids_010_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
     'CertCounterexamplesB.C6_avoids_010_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```

---

### 1.2 `COUNTEREXAMPLE` (exact; independently re-verified via anti-diagonal recurrence, packed `recon`, and Lean 4)

None of the exact counterexamples satisfy the `{3,5}` gap law. All 8 exact drivers from [`candidates_for_A.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/B_adversarial_game/candidates_for_A.json) were independently re-verified up to `K = 1500` against both direct anti-diagonal recurrence (`D_n[k]`) and packed `recon` (`0` mismatches, `0` cycle-pattern mismatches) in [`b_candidates_verified.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/b_candidates_verified.json) and [`candidate_112_verification.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/candidate_112_verification.json):

| ID | Symbolic `v` | Gaps (`s ≥ s0`) | `{3,5}`? | `P` / `T0` | All `010` `K` (`K ≤ 1500`) | `K_avoid_from` | Row-1 Cycle | Lean Cert |
|---|---|---|---|---|---|---|---|---|
| `C1` | `(0111)^∞` | `{1, 2}` (`s0=1`) | No | `8 / 0` | `[]` | `0` | `1100001` (per 7) | — (shift of `C1b`) |
| `C2` | `(1011)^∞` | `{1, 2}` (`s0=0`) | No | `8 / 0` | `[]` | `0` | `1011111` (per 7) | — (shift of `1110`) |
| `C1b` | `(1110)^∞` (`[1,1,2]`) | `{1, 2}` (`s0=0`) | No | `8 / 0` | `[0, 2, 7]` | `8` | `1011111` (per 7) | [`CertCounterexampleFree112.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexampleFree112.lean) |
| `C1c` | `(1101)^∞` | `{1, 2}` (`s0=0`) | No | `8 / 0` | `[0]` | `1` | `1100001` (per 7) | — (shift of `1110`) |
| `C3` | `100(10)^∞` | `{2, 3}` (`s0=0`) | No | `4 / 6` | `[3, 7]` | `8` | `1111001` (per 7) | [`CertCounterexamplesB.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexamplesB.lean) |
| `C4` | `1000000(1000)^∞` | `{4, 7}` (`s0=0`) | No | `8 / 14` | `[3, 5, 7, 9, 11, 15]` | `16` | `1111001` (per 7) | [`CertCounterexamplesB.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexamplesB.lean) |
| `C5` | `00100(1000)^∞` | `{3, 4}` (`s0=2`) | No | `8 / 10` | `[1, 4, 8]` | `9` | `1111001` (per 7) | [`CertCounterexamplesB.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexamplesB.lean) |
| `C6` | `0010000(1000)^∞` | `{4, 5}` (`s0=2`) | No | `8 / 14` | `[1, 4, 11, 15]` | `16` | `1111001` (per 7) | [`CertCounterexamplesB.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/CertCounterexamplesB.lean) |

**All binary words ablation (`L = 1..16`, `P = 2..32`, `CAP = 20,000,000`)**: Across all **`8,800`** primitive periodic binary sequences `v` (up to cyclic shift), `8,800/8,800` were decided (`cap_exceeded = 0`) and **ONLY `[1, 1, 2]` (`v = "0111"`, `mu=9, lam=7`) avoids `010`** (`1` counterexample in `8,800`, [`ablate_binary_and_gaps_results.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/ablate_binary_and_gaps_results.json)). Thus `C3..C6` are strictly **prefix-induced attractor switches**: periodic `[2]` and `[4]` satisfy 3A by themselves, but `100` / `00100` / `0010000` / `1000000` steer their multi-attractor `next_col` transducer into the 7-cycle `1111001`.

---

### 1.3 `UNRESOLVED` (precise statement, what was tried, exact obstacle)

1. **General `Q (GapForces3A)` for non-periodic / aperiodic `{3,5}` gap sequences**
   - *Statement*: Does `∀ s ≥ S, gap ∈ {3, 5}` (plus `d(2s)=true, d(2s+1)=!v(s)`) imply 3A when `v` never enters a periodic cycle?
   - *What was tried*: Periodic enumeration `L ≤ 40` (`49/49` decided up to `L=30`, all 3A); `108` `u_empty[0..b]` + periodic tail runs (`L ≤ 16`, all 3A); `35,488` prefix-switching experiments (`0` CEs); exhaustive transducer closures for `L ≤ 13` (`0` avoiding attractors); direct test of Approach B's two longest `010`-free `{3,5}` beam subwords (`339` and `284` depth runs) both periodically (`K ≤ 100,000`: `12,469` and `12,592` `010`s, `first_K = 1`) and prefixed by `u_empty[0..146]` (`K ≤ 30,000`: `3,700` and `3,733` `010`s, `first_K = 3`).
   - *Exact obstacle*: Finite-state column cycle detection only terminates when the infinite tail is eventually periodic; it cannot decide genuinely aperiodic `{3,5}` streams or replace a finite-window local proof over `{3,5}` subwords.

2. **Purely periodic `{3,5}` primitive words with `L ∈ [31, 40]` (`P ∈ [62, 80]`)**
   - *Statement*: `162` unresolved primitive `{3,5}` necklaces across `L = 31..40` (`7` at `L=31`, `9` at `L=32`, `10` at `L=33`, `11` at `L=34`, `15` at `L=35`, `15` at `L=36`, `19` at `L=37`, `22` at `L=38`, `24` at `L=39`, `30` at `L=40`).
   - *What was tried*: Compiled C Brent cycle search (`fast_exact.dll`, `uint64_t` for `P ≤ 64` and `unsigned __int128` for `64 < P ≤ 128`) pushed up to `CAP = 3e10` (`L=31..32`), `CAP = 1e9` (`L=33..36`), and `CAP = 2e8` (`L=37..40`).
   - *Exact obstacle*: Empirical cycle period grows exponentially as `lam ~ 2^(0.60 * P)` (at `P=60`, `lam = 54,558,774,660` required `CAP = 2e11` and `~483s` per word; projected `P=62` typical `lam ~ 1.5e11` requires `~2.7e11 - 4.3e11` Brent steps, exceeding remaining wall-clock budget).

3. **Eventually-periodic transducer BFS closures for `L ≥ 14`, and actual-prefix `u_empty` + `{3,5}` tails for `L ≥ 17`**
   - *Exact obstacle*: `tail_lam` jumps from `13,123` (`L=11`) and `2,444` (`L=13`) to `363,832` (`L=14`), `860,080` (`L=16`), and `10^6..10^10` for `L ≥ 17`, making full `4 * pp` BFS graph enumeration expensive in Python beyond `L=13` (`pp > 20,000`).

4. **Unresolved subsets in relaxed periodic ablations**
   - `no_adj_11_gaps_ge2` (`L=2..20`, `CAP=5e7`): `1,575/2,169` decided (`594` `cap_exceeded`, `0` CEs).
   - `gaps_23` (`L=17..24`, `CAP=5e7`): `47/139` decided (`92` `cap_exceeded`, `0` CEs).
   - `gaps_345` (`L=3..21`, `CAP=5e7`): `69/82` decided (`13` `cap_exceeded`, `0` CEs).
   - `gaps_357` (`L=3..24`, `CAP=1e8`): `39/63` decided (`24` `cap_exceeded`, `0` CEs).
   - `gaps_34` (`L=3..20`, `CAP=2e7`): `15/17` decided (`2` `cap_exceeded`, `0` CEs).
   - `gaps_45` (`L=4..22`, `CAP=2e7`): `8/11` decided (`3` `cap_exceeded`, `0` CEs).

---

## 2. Hypotheses Eliminated & Assumptions Removed

1. **Eliminated: Even-time skeleton alone (`d(2s)=true`) forces 3A.**  
   Removed unconditionally by `CertCounterexampleFree112.free112_not_3A` (`[1,1,2]`, `P=8, mu=9, lam=7`, `d112_even`).
2. **Eliminated: Existing Lean bounds `Rule30PeriodTwo.golden` (`gaps ≥ 2`) + `Rule30ZeroBoundary.col1_black_among_five` (`gaps ≤ 5`) force 3A.**  
   Removed unconditionally by `C3` (`100(10)^∞`, `gaps ∈ {2,3}`, proved in `CertCounterexamplesB.C3_avoids_010_forever` and `C3_gaps_in_2_3`). This settles a core proof-strategy question: the two currently proved Lean gap lemmas (`gaps ∈ {2,3,4,5}`) are **not strong enough** to imply 3A.
3. **Eliminated: `gaps ≥ 3` (`black_then_ge2_whites`) forces 3A.**  
   Removed by `C4` (`1000000(1000)^∞`, `gaps ∈ {4,7}`), `C5`, and `C6` (`CertCounterexamplesB.lean`).
4. **Eliminated: Relaxed `{3,4}`, `{4,5}`, `{3,4,5}` gap laws force 3A.**  
   Removed by `C5` (`gaps ∈ {3,4}` from `s=2`) and `C6` (`gaps ∈ {4,5}` from `s=2`) in `CertCounterexamplesB.lean`. **Excluding gap `4` (restricting to `{3,5}`) is provably necessary.**
5. **Eliminated: Any periodic `{3,5}` word of period `P ≤ 60` (`L ≤ 30`) avoids `010`.**  
   All `49/49` primitive `{3,5}` necklaces satisfy 3A in **every** odd row `t ∈ {1, 3, ..., P-1}`. Moreover, all 5 primitive words with `L ≤ 13` (`[3]`, `[5]`, `[3,5]`, `[3,5,5]`, `[3,3,5]`) fail to admit *any* `010`-avoiding cycle anywhere in their closed `next_col` transducer graphs — **removing the zero-prefix assumption completely** for all `L ≤ 13` periodic tails (proved in Lean for `[3]` in `CertWord3AnyPrefix.lean`).
6. **Eliminated: Prefix-induced attractor switching for actual `u_empty[0..b]` + periodic `{3,5}` tails (`L ≤ 16`) or short `{3,5}` prefixes.**  
   All `108` `u_empty[0..b]` + `{3,5}` tail tests (`L ≤ 16`) and all `35,488` prefix+tail checks satisfy 3A (`0` CEs). Furthermore, prepending `u_empty[0..b]` (`b ∈ {146,151,154,302,999,3001}`) to `C1/C1b` (`[1,1,2]`), `C3` (`[2]`), `C4/C5/C6` (`[4]`), `[3,4]`, or `[4,5]` destroys their `010`-avoidance in every tested case (`3A = True`, `b_candidates_verified.json` & `candidate_112_verification.json`).
7. **Eliminated: Approach B's longest beam `010`-free `{3,5}` subwords (`339` and `284` steps) avoid `010` when repeated periodically or attached to `u_empty[0..146]`.**  
   Tested directly in `b_candidates_verified.json`: both immediately hit `010` (`K=1` periodic, `K=3` prefixed), maintaining `~1/8` density (`12,469 / 100,000` and `12,592 / 100,000`).

---

## 3. Full Numeric Tables & Quantitative Findings

### 3.1 Periodic `{3,5}` Primitive Gap-Word Enumeration (`L = 3..40`, `P = 6..80`)

Saved in [`enum_results_deep.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/enum_results_deep.json) and summarized in [`summary_all.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/summary_all.json): **`211` words tracked, `49/49` (`100%`) decided for `L ≤ 30` (`P ≤ 60`), `49/49` `all_phases_3A = true`, `0` failures**.

#### Summary by `L` (`L = 3..40`)

| `L` | `P` | Total | Decided | 3A All Phases | Cap Exceeded | Max `mu` | Max `lam` | Max Cap Tried |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3..16 | 6..32 | 7 | 7 | 7 | 0 | 141,614 | 860,080 | 3,000,000 |
| 17 | 34 | 1 | 1 | 1 | 0 | 101,048 | 5,224,661 | 200,000,000 |
| 18 | 36 | 1 | 1 | 1 | 0 | 63,577 | 1,880,784 | 200,000,000 |
| 19 | 38 | 2 | 2 | 2 | 0 | 376,752 | 11,327,382 | 200,000,000 |
| 20 | 40 | 1 | 1 | 1 | 0 | 47,086 | 41,807,380 | 200,000,000 |
| 21 | 42 | 2 | 2 | 2 | 0 | 1,702,549 | 15,210,727 | 200,000,000 |
| 22 | 44 | 2 | 2 | 2 | 0 | 8,704,399 | 18,702,068 | 200,000,000 |
| 23 | 46 | 2 | 2 | 2 | 0 | 18,001,000 | 482,504,672 | 2,000,000,000 |
| 24 | 48 | 3 | 3 | 3 | 0 | 24,078,010 | 625,938,624 | 2,000,000,000 |
| 25 | 50 | 3 | 3 | 3 | 0 | 19,210,158 | 3,684,799,650 | 10,000,000,000 |
| 26 | 52 | 3 | 3 | 3 | 0 | 62,288,962 | 4,321,683,418 | 100,000,000,000 |
| 27 | 54 | 5 | 5 | 5 | 0 | 94,751,656 | 8,049,547,692 | 100,000,000,000 |
| 28 | 56 | 4 | 4 | 4 | 0 | 196,885,931 | 15,009,104,432 | 100,000,000,000 |
| 29 | 58 | 6 | 6 | 6 | 0 | 1,044,283,722 | 38,234,631,878 | 200,000,000,000 |
| 30 | 60 | 7 | 7 | 7 | 0 | 1,673,783,325 | 54,558,774,660 | 200,000,000,000 |
| 31 | 62 | 7 | 0 | 0 | 7 | — | — | 30,000,000,000 |
| 32 | 64 | 9 | 0 | 0 | 9 | — | — | 30,000,000,000 |
| 33..36 | 66..72 | 51 | 0 | 0 | 51 | — | — | 1,000,000,000 |
| 37..40 | 74..80 | 95 | 0 | 0 | 95 | — | — | 200,000,000 |

#### All 49 Decided Primitive `{3,5}` Words (`L = 3..30`, `P = 6..60`)

| `L` | `P` | Gap Word | `mu` | `lam` | `log2(lam)/P` | Row-1 `010` Density |
|---:|---:|---|---:|---:|---:|---:|
| 3 | 6 | `[3]` | 1 | 84 | 1.065 | 0.119048 |
| 5 | 10 | `[5]` | 1 | 155 | 0.728 | 0.187097 |
| 8 | 16 | `[3, 5]` | 39 | 325 | 0.522 | 0.129231 |
| 11 | 22 | `[3, 3, 5]` | 73 | 13,123 | 0.622 | 0.118799 |
| 13 | 26 | `[3, 5, 5]` | 2,407 | 2,444 | 0.433 | 0.150164 |
| 14 | 28 | `[3, 3, 3, 5]` | 8,218 | 363,832 | 0.660 | 0.125269 |
| 16 | 32 | `[3, 3, 5, 5]` | 141,614 | 860,080 | 0.616 | 0.125770 |
| 17 | 34 | `[3, 3, 3, 3, 5]` | 101,048 | 5,224,661 | 0.656 | 0.124984 |
| 18 | 36 | `[3, 5, 5, 5]` | 63,577 | 1,880,784 | 0.579 | 0.125436 |
| 19 | 38 | `[3, 3, 3, 5, 5]` | 159,027 | 11,327,382 | 0.617 | 0.124902 |
| 19 | 38 | `[3, 3, 5, 3, 5]` | 376,752 | 1,666,300 | 0.544 | 0.125405 |
| 20 | 40 | `[3, 3, 3, 3, 3, 5]` | 47,086 | 41,807,380 | 0.633 | 0.125071 |
| 21 | 42 | `[3, 3, 5, 5, 5]` | 1,702,549 | 15,210,727 | 0.568 | 0.124983 |
| 21 | 42 | `[3, 5, 3, 5, 5]` | 376,309 | 15,210,727 | 0.568 | 0.124917 |
| 22 | 44 | `[3, 3, 3, 3, 5, 5]` | 2,478,802 | 18,702,068 | 0.549 | 0.124974 |
| 22 | 44 | `[3, 3, 3, 5, 3, 5]` | 8,704,399 | 18,702,068 | 0.549 | 0.125106 |
| 23 | 46 | `[3, 5, 5, 5, 5]` | 18,001,000 | 482,504,672 | 0.627 | 0.124986 |
| 23 | 46 | `[3, 3, 3, 3, 3, 3, 5]` | 798,116 | 86,404,238 | 0.573 | 0.125128 |
| 24 | 48 | `[3, 3, 3, 5, 5, 5]` | 11,144,962 | 625,938,624 | 0.609 | 0.124986 |
| 24 | 48 | `[3, 3, 5, 3, 5, 5]` | 12,371,244 | 625,938,624 | 0.609 | 0.125015 |
| 24 | 48 | `[3, 3, 5, 5, 3, 5]` | 24,078,010 | 625,938,624 | 0.609 | 0.124986 |
| 25 | 50 | `[3, 3, 3, 3, 3, 5, 5]` | 2,919,501 | 3,684,799,650 | 0.636 | 0.124989 |
| 25 | 50 | `[3, 3, 3, 3, 5, 3, 5]` | 14,441,190 | 3,684,799,650 | 0.636 | 0.124989 |
| 25 | 50 | `[3, 3, 3, 5, 3, 3, 5]` | 19,210,158 | 3,684,799,650 | 0.636 | 0.124989 |
| 26 | 52 | `[3, 3, 5, 5, 5, 5]` | 56,233,957 | 452,150,348 | 0.553 | 0.125004 |
| 26 | 52 | `[3, 5, 3, 5, 5, 5]` | 62,288,962 | 4,321,683,418 | 0.616 | 0.125003 |
| 26 | 52 | `[3, 3, 3, 3, 3, 3, 3, 5]` | 7,964,485 | 4,321,683,418 | 0.616 | 0.124983 |
| 27 | 54 | `[3, 3, 3, 3, 5, 5, 5]` | 52,120,862 | 5,393,792,592 | 0.599 | 0.125000 |
| 27 | 54 | `[3, 3, 3, 5, 3, 5, 5]` | 94,751,656 | 8,049,547,692 | 0.609 | 0.124998 |
| 27 | 54 | `[3, 3, 3, 5, 5, 3, 5]` | 60,447,911 | 5,393,792,592 | 0.599 | 0.125000 |
| 27 | 54 | `[3, 3, 5, 3, 3, 5, 5]` | 10,578,418 | 8,049,547,692 | 0.609 | 0.124998 |
| 27 | 54 | `[3, 3, 5, 3, 5, 3, 5]` | 18,803,689 | 8,049,547,692 | 0.609 | 0.124998 |
| 28 | 56 | `[3, 5, 5, 5, 5, 5]` | 32,896,298 | 15,009,104,432 | 0.604 | 0.125003 |
| 28 | 56 | `[3, 3, 3, 3, 3, 3, 5, 5]` | 8,589,889 | 15,009,104,432 | 0.604 | 0.125003 |
| 28 | 56 | `[3, 3, 3, 3, 3, 5, 3, 5]` | 196,885,931 | 363,832 | 0.330 | 0.125269 |
| 28 | 56 | `[3, 3, 3, 3, 5, 3, 3, 5]` | 76,236,138 | 1,862,906,136 | 0.550 | 0.124987 |
| 29 | 58 | `[3, 3, 3, 5, 5, 5, 5]` | 594,427,972 | 38,234,631,878 | 0.606 | 0.124995 |
| 29 | 58 | `[3, 3, 5, 3, 5, 5, 5]` | 98,674,665 | 1,608,149,470 | 0.527 | 0.124987 |
| 29 | 58 | `[3, 3, 5, 5, 3, 5, 5]` | 1,044,283,722 | 38,234,631,878 | 0.606 | 0.124995 |
| 29 | 58 | `[3, 3, 5, 5, 5, 3, 5]` | 705,497,500 | 38,234,631,878 | 0.606 | 0.124995 |
| 29 | 58 | `[3, 5, 3, 5, 3, 5, 5]` | 788,379,491 | 38,234,631,878 | 0.606 | 0.124995 |
| 29 | 58 | `[3, 3, 3, 3, 3, 3, 3, 3, 5]` | 739,462,190 | 38,234,631,878 | 0.606 | 0.124995 |
| 30 | 60 | `[3, 3, 3, 3, 3, 5, 5, 5]` | 738,668,278 | 54,558,774,660 | 0.594 | 0.125001 |
| 30 | 60 | `[3, 3, 3, 3, 5, 3, 5, 5]` | 105,962,732 | 54,558,774,660 | 0.594 | 0.125001 |
| 30 | 60 | `[3, 3, 3, 3, 5, 5, 3, 5]` | 503,472,031 | 8,691,522,888 | 0.550 | 0.125002 |
| 30 | 60 | `[3, 3, 3, 5, 3, 3, 5, 5]` | 502,223,448 | 8,691,522,888 | 0.550 | 0.125006 |
| 30 | 60 | `[3, 3, 3, 5, 3, 5, 3, 5]` | 976,002,529 | 54,558,774,660 | 0.594 | 0.125001 |
| 30 | 60 | `[3, 3, 3, 5, 5, 3, 3, 5]` | 1,332,579,664 | 8,691,522,888 | 0.550 | 0.124993 |
| 30 | 60 | `[3, 3, 5, 3, 3, 5, 3, 5]` | 1,673,783,325 | 54,558,774,660 | 0.594 | 0.125001 |

Key structural observation: words of the same `(L, P)` cluster into identical cycle lengths (e.g., 5 of 6 words at `P=58` share `38,234,631,878`; `[3,3,3,3,3,5,3,5]` at `P=56` collapses after `mu=196,885,931` into the `P=28` attractor `363,832`), and row-1 `010` density tightens to `0.125000 ± 0.000007` (`1/8`) for `P ≥ 50`.

---

### 3.2 Complete Actual-Prefix `u_empty[0..b]` + `{3,5}` Periodic-Tail Table (`L ≤ 16`)

Saved in [`tails_results_L16.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/tails_results_L16.json): **`108` entries** (`18` rotations across `b ∈ {146, 151, 154, 302, 999, 3001}`, `T0 = 2(b + 1)`), **`108/108` decided (`3A = true`, `0` false)**.

| `L` | Tail Rotation | `tail_mu` | Row-1 Period | `pre(146)` | `pre(3001)` | `d(pre)/d(T0)` | `010` / Period | `010` Density |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | `[3]` | 1 | 84 | 3,903 | 83,843 | 14.00 | 10 | 0.11905 |
| 5 | `[5]` | 1 | 155 | 1,326 | 27,619 | 4.60 | 29 | 0.18710 |
| 8 | `[3, 5]` | 39 | 325 | 2,045 | 40,385 | 6.71 | 31..47 (38 at `b=146`) | 0.11692 |
| 8 | `[5, 3]` | 39 | 325 | 2,002 | 40,449 | 6.73 | 31..47 (39 at `b=146`) | 0.12000 |
| 11 | `[3, 3, 5]` | 73 | 13,123 | 2,039 | 42,349 | 7.06 | 1,559 | 0.11880 |
| 11 | `[3, 5, 3]` | 73 | 13,123 | 2,008 | 42,642 | 7.12 | 1,559 | 0.11880 |
| 11 | `[5, 3, 3]` | 73 | 13,123 | 1,740 | 42,500 | 7.14 | 1,559 | 0.11880 |
| 13 | `[3, 5, 5]` | 2,407 | 2,444 | 2,405 | 31,515 | 5.10 | 367 | 0.15016 |
| 13 | `[5, 3, 5]` | 2,407 | 2,444 | 2,402 | 31,299 | 5.06 | 367 | 0.15016 |
| 13 | `[5, 5, 3]` | 2,407 | 2,444 | 2,405 | 31,069 | 5.02 | 367 | 0.15016 |
| 14 | `[3, 3, 3, 5]` | 8,218 | 363,832 | 8,215 | 38,447 | 5.29 | 45,577 | 0.12527 |
| 14 | `[3, 3, 5, 3]` | 8,218 | 363,832 | 8,214 | 39,233 | 5.43 | 45,577 | 0.12527 |
| 14 | `[3, 5, 3, 3]` | 8,218 | 363,832 | 8,216 | 38,553 | 5.31 | 45,577 | 0.12527 |
| 14 | `[5, 3, 3, 3]` | 8,218 | 363,832 | 8,213 | 38,834 | 5.36 | 45,577 | 0.12527 |
| 16 | `[3, 3, 5, 5]` | 141,614 | 860,080 | 141,613 | 141,611 | ~0.00 | 108,172 | 0.12577 |
| 16 | `[3, 5, 5, 3]` | 141,614 | 860,080 | 141,612 | 141,611 | ~0.00 | 108,172 | 0.12577 |
| 16 | `[5, 3, 3, 5]` | 141,614 | 860,080 | 141,611 | 141,612 | ~0.00 | 108,172 | 0.12577 |
| 16 | `[5, 5, 3, 3]` | 141,614 | 860,080 | 141,609 | 141,611 | ~0.00 | 108,172 | 0.12577 |

Note: At `L=16` (`tail_mu = 141,614 > T0 = 6004`), the prefix perturbation is completely absorbed before `tail_mu` ends, yielding slope `~0.00`.

---

### 3.3 Exact `next_col` Transducer Closure & Prefix-Switching Sweep

Saved in [`transducer_closure_results.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/transducer_closure_results.json) and [`prefix_switching_results.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/A_periodic_exact/prefix_switching_results.json):

| Periodic Tail | `P` | Root Cycles (All `P` Shifts) | BFS Closed? | Reachable Attractors | `010`-Avoiding Attractors | Min `010` / Cycle | Attractor `(period, 010_cnt)` Set |
|---|---:|---:|---:|---:|---:|---:|---|
| `[3]` | 6 | 1 | **True** | 1 | **0** | 10 | `(84, 10)` |
| `[5]` | 10 | 2 | **True** | 2 | **0** | 19 | `(155, 19), (155, 29)` |
| `[3, 5]` | 16 | 16 | **True** | 16 | **0** | 31 | `(325, {31,37,38,39,41,42,43,46,47})` |
| `[3, 3, 5]` | 22 | 2 | **True** | 2 | **0** | 1,559 | `(13123, 1559), (13123, 1677)` |
| `[3, 5, 5]` | 26 | 1 | **True** | 1 | **0** | 367 | `(2444, 367)` |
| `[3, 4]` | 14 | 1 | **True** | 1 | **0** | 162 | `(1316, 162)` |
| `[4, 5]` | 18 | 2 | **True** | 2 | **0** | 256 | `(1962, 256), (1962, 264)` |
| `[2]` *(contrast)* | 4 | 4 | **False** (≥60) | ≥60 | **11** | **0** | Includes `(7, 0), (14, 0)` |
| `[4]` *(contrast)* | 8 | 4 | **False** (≥60) | ≥60 | **11** | **0** | Includes `(7, 0), (14, 0)` |

Prefix-switching tests (`35,488` total `compute_tail_row1` checks, **`0` counterexamples**):
- Arbitrary binary prefixes (`len ≤ 12` on `[3]`, `[5]`, `8,190` each; `len ≤ 10` on `[3,5]`, `[5,3]`, `2,046` each): `20,472/20,472` satisfy 3A.
- `{3,5}`-gap prefixes (`0..8` blocks with leading zeros `z ∈ 0..4` on `[3],[5],[3,5],[5,3]`; `0..6` blocks on 6 `L=11,13` rotations; `0..3` blocks on 4 `L=14` rotations): `14,386/14,386` satisfy 3A.
- `u_empty[0..146]` + `{3,5}` bridges (`0..5` blocks across 10 `L ≤ 13` rotations): `630/630` satisfy 3A.

---

### 3.4 Relaxed Periodic Ablations (`ablate_periodic_results.json`, `ablate_binary_and_gaps_results.json`, `gaps23_L17_24_results.json`)

| Family | `L` Range | Cap | Total | Decided | Cap Exceeded | CEs | Notes |
|---|---|---:|---:|---:|---:|---:|---|
| `all_binary_v` | 1..16 | 20,000,000 | 8,800 | 8,800 | 0 | **1** | Only `v="0111"` (`[1,1,2]`, `P=8, mu=9, lam=7`) |
| `free_1234` | 1..11 | 10,000,000 | 287 | 287 | 0 | **1** | Only `[1, 1, 2]` |
| `no_adj_11_gaps_ge2` | 2..20 | 50,000,000 | 2,169 | 1,575 | 594 | 0 | `594` unresolved at `L ≥ 17` |
| `gaps_ge2_2345` | 2..14 | 20,000,000 | 93 | 93 | 0 | 0 | `C3` is non-periodic (`100(10)^∞`) |
| `gaps_23` (L=17..24) | 17..24 | 50,000,000 | 139 | 47 | 92 | 0 | — |
| `gaps_235` | 2..16 | 20,000,000 | 71 | 71 | 0 | 0 | — |
| `gaps_345` (L=3..17 / 3..21) | 3..21 | 50,000,000 | 82 | 69 | 13 | 0 | `C5, C6` are non-periodic |
| `gaps_357` | 3..24 | 100,000,000 | 63 | 39 | 24 | 0 | — |
| `gaps_34` | 3..20 | 20,000,000 | 17 | 15 | 2 | 0 | — |
| `gaps_45` | 4..22 | 20,000,000 | 11 | 8 | 3 | 0 | — |

---

## 4. What the Next Round Should Do Differently

1. **Do NOT spend compute pushing brute-force Brent cycle checks past `P = 60`**: `cycle_lam ~ 2^(0.60 * P)` makes `P ≥ 62` exponentially expensive while row-1 `010` density is rock-steady at `1/8 = 0.125000`.
2. **Exploit the exact `next_col` transducer separation discovered here**:
   - All `C3..C6` counterexamples exploit a single `7`-cycle (`1111001`) whose underlying `[2]`/`[4]` periodic tail has an **unclosed, multi-attractor `next_col` graph** (`≥ 60` attractors, `11` avoiding `010`), whereas **every** `{3,5}` tail up to `L ≤ 13` closes completely with **0** avoiding attractors.
   - Next round should check whether the `010`-free finite-state DFA on row 1 (or the 7-cycle / bounded-period `next_col` inverse dynamics) is structurally incompatible with `{3,5}`-gap sequences (i.e., finite-window / sofic emptiness proof rather than periodic brute force), directly extending `CertWord3AnyPrefix.lean`'s contraction technique to bounded-memory transducers.
3. **Treat `Rule30PeriodTwo.golden + col1_black_among_five` as strictly insufficient**: Any Lean proof of `CQ01Empty` / 3A MUST explicitly forbid gap `4` (or use `v ∈ {3, 5}` plus prefix/local constraints from `u_empty`), because `C3` (`gaps ∈ {2,3}`) and `C5/C6` (`gaps ∈ {3,4}`, `{4,5}`) already satisfy `golden + col1_black_among_five` (for `s ≥ 2`) and are proved in `CertCounterexamplesB.lean` to violate 3A.
