# Approach C (`C_sofic_transfer`) — Symbolic Dynamics Transfer Report

**Working directory:** [C_sofic_transfer](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer)  
**Lean module:** [SoficTransfer.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/SoficTransfer.lean) (834 lines; verified cleanly with local Lean `4.35.0` via `lake.exe env lean`, `EXIT=0`, 0 errors, 0 warnings; full verification log in [lean_verify.log](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/lean_verify.log))  
**Consolidated JSON data:** [sofic_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/sofic_results.json), [variants_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/variants_results.json), [zodd_analysis.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/zodd_analysis.json), [certificates_and_entropies.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/certificates_and_entropies.json), [final_summary.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/final_summary.json), [Y_automaton_verified.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/Y_automaton_verified.json), [R_odd_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/R_odd_results.json), [task5_and_ether_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/task5_and_ether_results.json), [periodic_and_absorption.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/periodic_and_absorption.json), [cycles_deep_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/cycles_deep_results.json), [zodd_tails_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/zodd_tails_results.json).

---

## 1. Executive Summary

Approach C derived the exact 3-cell local Rule 30 boundary map `F`, characterized the row-1 `010`-avoidance subshift `Y = F^{-1}(010-free)` via `BAD5`, and computed all maximal `F`-invariant and `F^2`-invariant subshifts (`Z`, `Z_{>= 1}`, `Z_odd`, `Z_even`):

1. **Exact local characterization (`BAD5`, proved in Lean):** Row `t + 1` of `zrow L` contains `010` at `(K+1, K+2, K+3)` iff the length-5 block at row `t` (`K..K+4`) lies in `BAD5 = {00011, 01101, 10101, 11101}`. The minimized automaton for `Y` has **7 right-resolving states** (9 minimal factor DFA states), growth rate `lambda_Y ≈ 1.754878`, and topological entropy `h(Y) ≈ 0.811370` bits/bit. Verified with **0 mismatches** over `39,997` depths on `Psi empty` (`5,017` occurrences of `010` = `5,017` `BAD5` windows = `5,017` automaton exits).
2. **Complete `Z` and `Z_odd` collapse (`0.0` entropy):** Both `Z = R({0..5})` (stabilizing at `M=4`/`5` with **7** RR states and 3 periodic orbits `{0, 1, 00111}`) and `Z_odd = R({1,3,...,15})` (corresponding to `two_step_shift` on odd rows `2n+1`) collapse to **zero-entropy finite unions of disjoint primitive periodic orbits with 0 connecting words and 0 transient nodes**. Specifically, `Z_odd` stabilizes at row `15` (8 odd rows, `1..15`) with **76** RR states, **151** minimal factor DFA states, exactly **76** words of every length `>= 11`, **53** minimal forbidden words of lengths `4..12` (so `Z_odd` is an SFT of order 12), and **14 disjoint primitive cycles** (`sum of periods = 76`).
3. **Refutation of unconstrained Uniform/8-shift 3A and Task-3 `Z`-transfer (COUNTEREXAMPLE proved in Lean):** `f1000(s) := (s % 4 == 0) = (1000)^inf` produces `Theta f1000 = 0101110001 ++ (0000001)^inf` (Attractor 4, Rule 30's period-7 Ether), with exact temporal period `8` (`zrow (Theta f1000) 8 = Theta f1000`). In Lean (`decide`, zero `sorry`), row 1 of `Theta f1000` avoids `010` at `(K+1, K+2, K+3)` for **every** `K : Nat`, and every shift `sigma^n f1000` avoids row-1 `010` for all `K >= 9`. Meanwhile `Theta f1000` hits `010` infinitely often in row 0, proving `Theta f1000 ∈ Z_odd \ Z`!
4. **Sharp entropy separation in Task 5 (`Y`-survival vs `{3,5}` gap law):** Staying in `Y` imposes an entropy penalty of `2 * (1 - h(Y)) ≈ 0.377259` bits per `s`-step (survival factor `lambda_Y^2 / 4 ≈ 0.769899`). Unconstrained `f` (`net = 1.5398`), `no_00` (`1.2457`), `no_00_no_11111` (`1.1811`), and even `Rule30PeriodTwoWidth6` `col1_w6` (`1.0455`, exploding to `120,000+` surviving branches at `s=166` for `K0=10`) are all **supercritical** and admit non-periodic `Y`-survivors. Only `{3,5}` gap-law `f` (`lambda = 1.193859`, `0.255633` bits/`s`-step, **net factor `0.919151 < 1`**) is **subcritical**: all `165,180` tested periodic `{3,5}` gap-words die by `s <= 4`, and exact BFS suffers complete extinction (`final = 0`) for every tested cutoff `K0 <= 100` and all 256 `S=8` unconstrained prefixes.
5. **Formal Lean certification (`W = 13` 29-shift `Z_odd` collapse, pure `decide +kernel`, zero `sorry`):** Because `D_inter_1..15` has 4,257 states, we proved in Lean via 29 iterations of width-13 SFT elimination (`w13Mask 0..28`, `2464 -> 1176 -> ... -> 76`) that any configuration avoiding `010` on rows `1, 3, ..., 57` across a causal cone of width `125` (or 29 consecutive shifts of `f` via `two_step_shift`) forces its central length-13 window into `Z_odd` (`76` words, and its length-11 subwords into `L_{11}(Z_odd)`).

---

## 2. Complete Characterization of `Y`, `Z`, `Z_odd`, and Related Subshifts

### 2.1 Local Map `F` and Minimized `Y = F^{-1}(010-free)`
From `Rule30ZeroBoundary.zrow_succ`, for any row `x = zrow L t` with wall `x(0) = false`:
$$F(x)(j) = x(j+1) \oplus (x(j) \lor x(j-1)) \quad (j \ge 1), \qquad F(x)(0) = 0.$$
A row-1 `010` at `(K+1, K+2, K+3)` occurs iff `x[K..K+4] ∈ BAD5 = {00011, 01101, 10101, 11101}`.
- Minimized right-resolving automaton for `Y` ([Y_automaton_verified.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/Y_automaton_verified.json)): **7 states** (`0: {0000,1000}`, `1: {0001}`, `2: {0010}`, `3: {0011,0101,0111,1011,1111}`, `4: {0100,1100}`, `5: {0110,1010,1110}`, `6: {1001}`); **9** minimal factor DFA states.
- Growth rate `Y_lam_bit = 1.7548776662466927`, entropy `h(Y) = 0.811370462751649` bits/bit (`certificates_and_entropies.json`).

### 2.2 Subshift Comparison Table (`Z`, `Z_{\ge 1}`, `Z_odd`, `Z_even`)

| Subshift | Rows `S` | Stabilizes at | RR States | Min Factor DFA | Word Saturation | Entropy | Disjoint Cycles (`0` transients, `0` inter-SCC edges) | Finite-Word DFA `D_inter` / Collar |
|---|---|---|---|---|---|---|---|---|
| `Z` | `[0,1,2,3,4,5]` | `M = 4/5` (checked `6`) | **7** | **13** | `7` for len `>= 4` | `0.0` | **3** cycles: `0`(1), `1`(1), `00111`(5) | `D_inter(0..5)` = **50** states; `R0 = 6` (`width = 17`) |
| `Z_{>= 1}` | `[1,2,3,4,5]` | `M = 5` (checked `7`) | **15** | **29** | `15` for len `>= 6` | `0.0` | **5** cycles: `0`(1), `1`(1), `001`(3), `00001`(5), `00111`(5) | `D_ge1` = **100** states; `R0 = 7` (`width = 21`) |
| `Z_odd` | `[1,3,...,15]` | `n = 7` (row `15`, checked `17`) | **76** | **151** | **76** for len `>= 11` | `0.0` | **14** cycles (periods sum to **76**; see §2.3) | `D_inter(1..15)` = **4257** (`rev = 6939`), `R_inf = 3472`; `(cL=32, cR=8)` (`width = 51`), `R0 = 32` (`width = 76`) |
| `Z_even` | `[0,2,...,14]` | `n = 7` (row `14`, checked `16`) | **40** | **79** | `40` for len `>= 10` | `0.0` | **9** cycles: `0`(1), `1`(1), `011`(3), `0111`(4), `00111`(5), `01111`(5), `0000111`(7), `0110111`(7), `0111111`(7) | — |

### 2.3 Exact `Z_odd` Characterization (Cycles, Staging, Forbidden Words, `F^2` Dynamics)
- **Why there are 76 words of every length `>= 11`:** `Z_odd` has **zero** transient nodes, **zero** inter-SCC edges, and **zero** connecting words (`zodd_analysis.log`, `probe_rev.log`). Note that `variants.py` initially searched cycles up to period 10 and therefore missed the primitive period-14 cycle `00010001010011`. The 14 disjoint primitive cycles (`sum = 1+1+3+4+4+5+5+5+6+7+7+7+7+14 = 76`) account for all 76 words of length `>= 11`.
- **Stage-by-stage collapse along odd rows** (`probe_collapse_details.log`, `probe_rev.log`):
  - `S = [1]`: `rr = 7`, `D_inter` = `10`
  - `S = [1,3]`: `rr = 24`, `D_inter` = `47`
  - `S = [1..5]`: `rr = 76`, `D_inter` = `178`
  - `S = [1..7]`: `rr = 130`, `D_inter` = `517`
  - `S = [1..9]`: `rr = 210`, `D_inter` = `1069`
  - `S = [1..11]`: `rr = 183`, `D_inter` = `1970`
  - `S = [1..13]`: `rr = 76` (`sccs = 14`), **still has `6` inter-SCC edges and `39` connecting words**, `D_inter` = `3024`
  - `S = [1..15]`: `rr = 76` (`sccs = 14`), **`inter = 0`, `conn = 0`**, `stab_len = 11`, `D_inter` = `4257`
- **53 minimal forbidden words (SFT of order 12):** `2` (len 4), `2` (len 5), `3` (len 6), `8` (len 7), `11` (len 8), `8` (len 9), `11` (len 10), `4` (len 11), `4` (len 12), and `0` new at len 13 (`probe_collapse_details.log`).
- **Four basins under `F` / `F^2`:**
  1. **Attractor 1 (`0^\infty` basin, 11 words):** `0`(1), `1`(1), `001`(3), `000101`(6) -> all reach `0^\infty` in `<= 4` steps of `F` (`F^4`), corresponding to `FinSupp (Theta (sigma^2 f))` (`¬ Q01` if reached).
  2. **Attractor 2 (`(00111)^\infty` basin, 15 words):** `00111`(5), `00001`(5), `00101`(5) -> all reach `(00111)^\infty` in `<= 3` steps of `F` (`<= 4` steps of `F^2`), landing in `Z`.
  3. **Attractor 3 (`(0001)^\infty` basin, 8 words):** `0001`(4), `0011`(4) -> enter the `F`-2-cycle `(0001)^\infty <-> (0111)^\infty` (`(0001)^\infty` fixed under `F^2`).
  4. **Attractor 4 (Ether basin, 42 words):** `0000001`(7), `0001001`(7), `0010011`(7), `0011111`(7), `00010001010011`(14) -> all enter the `F`-4-cycle `(0000001)^\infty -> (0000111)^\infty -> (0010011)^\infty -> (0111111)^\infty -> (0000001)^\infty` (`(0000001)^\infty <-> (0010011)^\infty` under `F^2`, Rule 30's period-7 Ether).

---

## 3. Resolution of Candidates (Status, Proofs, Counterexamples, Obstacles)

### Candidate 1 (`PROVED`): Exact Local `BAD5` Characterization & Shift Lifting
- **Module:** [SoficTransfer.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/SoficTransfer.lean)
- **Theorems:** `local_010_iff_inBAD5`, `zrow_succ_010_iff_BAD5`, `zrow_row1_010_iff_BAD5_pos`, `zrow_row1_010_at_0_iff_BAD5`, `zrow_odd_Theta_eq`, `zrow_odd_Theta_010_iff_BAD5`, `recon_alt_row1_010_iff_BAD5`.
- **Exact `#print axioms` ([lean_verify.log](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/lean_verify.log)):**
  ```text
  'Ruliology.CellularAutomata.SoficTransfer.local_010_iff_inBAD5' does not depend on any axioms
  'Ruliology.CellularAutomata.SoficTransfer.zrow_succ_010_iff_BAD5' does not depend on any axioms
  'Ruliology.CellularAutomata.SoficTransfer.zrow_row1_010_iff_BAD5_pos' depends on axioms: [propext, Quot.sound]
  'Ruliology.CellularAutomata.SoficTransfer.recon_alt_row1_010_iff_BAD5' depends on axioms: [propext, Quot.sound]
  ```

### Candidate 2 (`PROVED` for 29 shifts / `W=13` in Lean; 8 shifts `m=15` verified in Python): Finite-Horizon `Z_odd` Collapse Lemma
- **Exact statement proved in Lean (`decide +kernel`, zero `sorry`):**
  Let `zrow (Theta f) (2*n + 1) k = zrow (Theta (fun s => f (s + n))) 1 k` (`zrow_odd_Theta_eq`). Notice depth `k` in row `2*n + 1` reads row `0` across `[k - (2*n + 1) .. k + (2*n + 1)]` (`zrow_cone_eq`). In `finite_horizon_collapse_Z_odd` / `theta_shifts_collapse_Z_odd` / `theta_shifts_collapse_Z_odd_11`: if `29` consecutive shifts `n = 0..28` avoid row-1 `010` at `(k+1, k+2, k+3)` across the causal cone `K + 2*n ≤ k ≤ K + 120 - 2*n` (`K ≥ 1`), then by 29 iterations of width-13 `F^2` elimination (`w13Mask 0..28`: `2464 -> 1176 -> ... -> 76`, verified by `step_sound_all`, `mask0_eq_noBAD5`, `mask28_eq_zodd13`, `zodd13_sub11_sound`, `zodd13_popcount_check`), the central length-13 window `(Theta f)[K+56 .. K+68]` lies in `L_{13}(Z_odd)` (`76` words) and its three length-11 subwords lie in `L_{11}(Z_odd)` (`76` words).
- **Exact `#print axioms` ([lean_verify.log](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/lean_verify.log)):**
  ```text
  'Ruliology.CellularAutomata.SoficTransfer.zodd13_popcount_check' depends on axioms: [propext]
  'Ruliology.CellularAutomata.SoficTransfer.finite_horizon_collapse_Z_odd' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  'Ruliology.CellularAutomata.SoficTransfer.theta_shifts_collapse_Z_odd' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  'Ruliology.CellularAutomata.SoficTransfer.theta_shifts_collapse_Z_odd_11' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  ```
- **Remaining gap for the tightest `n = 0..7` (8-shift) bound:** Porting the 4,257-state DFA `D_inter_1..15` (`cL=32, cR=8`, `width=51`, symmetric `R0=32`, `width=76`) into Lean kernel `decide` was replaced by the clean 29-shift `W=13` SFT certificate to stay within fast kernel evaluation; the exact 8-shift finite-word DFA collapse is established via Python DFA minimization in [zodd_analysis.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/zodd_analysis.json) and [R_odd_results.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/R_odd_results.json).

### Candidate 3 (`COUNTEREXAMPLE`, PROVED in Lean + re-verified in Python): Unconstrained Uniform/8-Shift 3A & Naive Task-3 `Z`-Transfer
- **Exact statement refuted:**
  1. *(Unconstrained Uniform/8-Shift 3A)*: "For every driver `f : Nat -> Bool`, at least one of the 8 shifts `n = 0..7` (or all shifts beyond some linear/finite cutoff) has `010` infinitely often in row 1 of `Theta (sigma^n f)`."
  2. *(Naive `Z`-transfer)*: "If all shifts eventually avoid row-1 `010`, then `Theta f` eventually enters `Z`."
- **Counterexample witness (`f1000`):** `f1000 s := (s % 4 == 0)` = `(1000)^inf`.
  - `Theta f1000` equals `0101110001` for `k < 10`, followed by `(0000001)^inf` (`(k % 7 == 2)`) for all `k >= 10` (Attractor 4, period-7 Rule 30 Ether), with exact temporal period `8` (`zrow th1000 8 = th1000`).
  - Proved in [SoficTransfer.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/SoficTransfer.lean):
    - `Theta_f1000_eq`: `Theta f1000 = th1000`
    - `f1000_avoids_010_row1_everywhere`: `∀ K, is010 (zrow (Theta f1000) 1 (K+1)) (zrow (Theta f1000) 1 (K+2)) (zrow (Theta f1000) 1 (K+3)) = false` (completely `010`-free on row 1 at `(K+1..K+3)` for ALL `K >= 0`!).
    - `f1000_all_shifts_avoid_010_from_9`: `∀ n K, 9 ≤ K → is010 (zrow (Theta (fun s => f1000 (s + n))) 1 (K+1)) ... = false` (constant cutoff `K = 9` across **all** shifts `n`!).
  - Independently re-verified in [check_f1000_and_dfa.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/check_f1000_and_dfa.py) and [final_summary.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/final_summary.json) (to `K = 2000`: shifts `0..3` have row-1 `010` at `[]`, `[1,3,8]`/`[0,2,7]`, `[1]`/`[0]`, `[]` under 0/1-based triple start, and row-0 `010` counts `286, 286, 287, 285`, showing `Theta f1000 ∈ Z_odd \ Z`).
- **Exact `#print axioms` ([lean_verify.log](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/lean_verify.log)):**
  ```text
  'Ruliology.CellularAutomata.SoficTransfer.Theta_f1000_eq' depends on axioms: [propext, Quot.sound]
  'Ruliology.CellularAutomata.SoficTransfer.f1000_avoids_010_row1_everywhere' depends on axioms: [propext, Quot.sound]
  'Ruliology.CellularAutomata.SoficTransfer.f1000_all_shifts_avoid_010_from_9' depends on axioms: [propext, Quot.sound]
  ```

### Candidate 4 (`COUNTEREXAMPLE` for general & supercritical classes — Task 5 Outside `{3,5}`-Gap): Staying in `Y` Forever
- **Outside `{3,5}`-gap, `Theta f` CAN stay in `Y` forever while remaining infinite:**
  - *Periodic witness (proved in Lean):* `f1000 = (1000)^inf` keeps `Theta f1000` in `Z_odd ⊆ Y` everywhere (`f1000_avoids_010_row1_everywhere`), and `!f1000` violates `{3,5}`-gap (`(0111)^inf` has adjacent `1`s at every period).
  - *Entropy & non-periodic survival sweep ([certificates_and_entropies.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/certificates_and_entropies.json), [followup.log](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/C_sofic_transfer/followup.log)):*

| Driver class | Growth `lambda` per `s` | Entropy (bits/`s`) | Net factor `lambda * lambda_Y^2 / 4` | Regime | Empirical survival / longest horizon |
|---|---:|---:|---:|---|---|
| `unconstrained` | `2.000000` | `1.000000` | **1.539798** | Supercritical | `K0=0` lookahead=22 DFS reaches `s=300` (`176` binary splits, `tail[100:]` period=`None`); plus exact periodic survivor `f1000` |
| `no_00` | `1.618034` | `0.694242` | **1.245723** | Supercritical | `K0=0` dies at `s=4`; `K0=10,20` hit `50,000` branch cap (`trunc=True`) |
| `no_00_no_11111` | `1.534158` | `0.617447` | **1.181146** | Supercritical | `K0=0` dies at `s=4`; `K0=10` lookahead=20 DFS reaches `s=200` (`36` splits, `tail[80:]` period=`None`) |
| `col1_w6` (`Rule30PeriodTwoWidth6`) | `1.358001` | `0.441485` | **1.045524** | Supercritical | `K0=0` dies at `s=4` (`82,192` periodic words `glen<=7` die by `s<=4`); **`K0=10` explodes monotonically to `120,000` at `s=166` (`trunc=True`)** |
| **`gap35`** (`{3,5}` gap-law) | **`1.193859`** | **`0.255633`** | **`0.919151`** | **Subcritical** | **Exact extinction (`final=0, trunc=False`) at ALL `K0 ∈ {0,10,20,40,50,60,70,80,90,100}`** (`max_s ≤ 140`); all `165,180` periodic words (`glen≤12`) die by `s≤4`; all `256` `S=8` prefixes die by `max_s=50` |

### Candidate 5 (`UNRESOLVED`): Task 3 Restricted to Non-Periodic / `{3,5}` Gap-Law `f`, Task 5 Within `{3,5}` Gap-Law, and `GapForces3A`
- **Precise open statements:**
  1. *(Gap / Non-Periodic 8-shift 3A):* For every `{3,5}` gap-law `f` (or every non-eventually-periodic `f`), at least one shift `n ∈ {0..7}` (or `n ∈ {0..28}`) hits row-1 `010` infinitely often.
  2. *(Task 5 inside `{3,5}` gap-law / `GapForces3A`):* Every `{3,5}` gap-law `f` hits row-1 `010` infinitely often (`Theta f` cannot stay eventually in `Y`).
- **Evidence established:**
  - **All 14 `Z_odd` cycles vs `InX` (`cycles_deep.log`, `part3.log`):**
    - `Boundary m=16` and `m=18`: for `0^\infty`, `(00111)^\infty`, `(0001)^\infty`, all `2^{16}` prefixes `P` per phase died (`max_InX_s = 16, 19, 16`, `survivors = 0`); for `(0000001)^\infty`, both `m=16` and `m=18` had **5** survivors (`phase=4`), ALL having `f` eventually `(1000)^\infty` after prefixes `empty, 00, 1110, 0110, 1100` (which violates `{3,5}` gap-law and periodicity).
    - Deep DFS (`s0<=14` unconstrained, `s0<=12` period-7 cycles, `s0<=22` `no_00`, `s0<=50` `gap35`): **0** non-`(1000)^\infty` hits on any of the 14 cycles!
    - Defect perturbations of `f1000` (`base_s=20..23, width=1..8`, `probe_rev.log`): **0** surviving `s <= 250`.
  - **8-shift test on `u empty` (`S=20000, K<=39998`, `task5_and_ether.log`):** Every shift `n=0..7` has `4,879–5,081` occurrences of `010` (`max_gap` `64–79` per shift); union has `24,436` positions with `max_gap = 13`. `Psi empty` stays inside `L_{11}(Z_odd)` on only `1,440` of `39,989` windows (`max_run = 13`).
- **Exact obstacles blocking closure:**
  1. **Single-driver gap vs multi-shift collapse:** `Z_odd` collapse requires `010`-freeness across `8` shifts (`29` in Lean `W=13`) simultaneously; a single driver's row-1 `010`-avoidance leaves positive entropy (`Y`) unless combined with `{3,5}` directly.
  2. **`FinSupp` / Attractor-1 circularity for gap-law 8-shift 3A:** By `Avoid010SurvivorObstruction.finSupp_row0_implies_avoids010From`, `FinSupp (Theta (!v))` implies **every** shift `n` avoids row-1 `010` from `W` onward (landing in Attractor 1's `0^\infty` orbit). Thus proving 8-shift 3A for all `{3,5}` gap-law `f` unconditionally is **at least as hard as `Gap => CQ01Empty`**, unless Attractors 1–4 are each eliminated directly (`(1000)^\infty` violates `{3,5}`, `(00111)^\infty` and `(0001)^\infty` reject `InX` up to `m=18` with defect speeds `+1/3` and `+1/2`, and `0^\infty` fails `InX` up to `m=18`, but unbounded `m`/`s0` elimination remains open).
  3. **Non-locality of `{3,5}` in `Y`:** `{3,5}` constrains column `-1` (`v`), which couples to row `0`/`1` via the full prefix (`recon_aff`). Although net branching `0.919 < 1` causes empirical extinction for all `K0 ≤ 100` (`max_s ≤ 140`) and all `165,180` periodic words (`s ≤ 4`), maximal `010`-free span grows with `K0` (`4 -> 140` as `K0: 0 -> 100`), preventing a naive bounded-horizon proof over arbitrary prefixes.

---

## 4. Hypotheses Eliminated / Assumptions Removed

1. **Eliminated:** *"All-shift (or 8-shift) row-1 `010`-avoidance implies `Theta f` eventually enters `Z` (and hence `f` is non-periodic / contradicts `InX`)."* Refuted unconditionally by `f1000` in Lean (`f1000_all_shifts_avoid_010_from_9`), which lands in `Z_odd \ Z` (the Ether orbit `(0000001)^inf`).
2. **Eliminated:** *"Z_odd has transient/connecting words explaining `76` words of length `11`."* `Z_odd` has **0** transient nodes and **0** connecting edges; the count `76` is exact `1+1+3+4+4+5+5+5+6+7+7+7+7+14` from 14 disjoint simple cycles (recovering the period-14 cycle `00010001010011` missed by bounded period-10 search).
3. **Eliminated:** *The "linear cutoff growth" assumption in Task 3 for `Z_odd` rigidity.* Because `Z_odd` is an SFT of order 12 (and finite-word DFA `D_inter_1..15` forces `Z_odd` with collar `cL=32, cR=8`, and `W=13` SFT elimination closes in 29 steps), arbitrary finite cutoffs `K_0..K_7` (`K_0..K_{28}`) already force `Theta f` beyond `max K_n + O(1)` into `Z_odd`.
4. **Eliminated:** *"Row-1 `010`-avoidance forces `FinSupp` under unconstrained `f` or even under `Rule30PeriodTwoWidth6` (`col1_w6`)."* Refuted both by `f1000` (Lean-proved) and by `col1_w6` supercriticality (`1.0455 > 1`, reaching `120,000` surviving branches at `s=166` for `K0=10`).
5. **Eliminated:** *"Periodic `{3,5}` gap-law drivers can sustain `Y`."* All `165,180` tested periodic `{3,5}` gap words hit `BAD5` within `s ≤ 4` (`k ≤ 5`).

---

## 5. What the Next Round Should Do Differently

1. **Formalize/exploit the subcritical `0.919 < 1` mechanism rather than unconstrained `Y` transfer:** Unconstrained `Y`, `no_00`, and `col1_w6` are all provably supercritical (`> 1`); symbolic dynamics without the `{3,5}` gap law cannot close `GapForces3A`. Focus directly on proving an explicit Lyapunov / potential contraction on `(D_{2s-1}, D_{2s}, BAD5-suffix)` forced by `110` / `11110` blocks (`5` or `9` consecutive `1`s in `alt(!v)`).
2. **Direct elimination of Attractors 1–4 for `{3,5}` gap-law `f` (`InX` wall-defect analysis):** For `Z_odd`-tail exclusion under 8-shift avoidance, prove via finite-automaton / boundary-defect analysis that NO prefix `P` against `(00111)^inf` (speed `+1/3`) or `(0001)^inf` (speed `+1/2`) preserves `InX` forever, and characterize the `(0000001)^inf` boundary attractor (`(1000)^inf` up to finite prefix, immediately violating `{3,5}`!). Only Attractor 1 (`0^inf`) reduces to `CQ01Empty`.
3. **Tightening Lean `Z_odd` collapse from `29` shifts (`W=13`) to `8` shifts (`m=15`) if needed:** If an 8-shift Lean theorem is required later, encode the 4,257-state `D_inter_1..15` transition table as a depth-13 binary tree (`BTree`) rather than iterating a 4,257-element list, avoiding $O(N)$ kernel lookup blowup.
