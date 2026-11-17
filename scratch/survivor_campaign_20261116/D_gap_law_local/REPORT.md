# Approach D Final Report: Removal of Assumption `u_empty_gaps` via Width-16 Finite Trap in Lean 4

## Executive Summary

- **Assumption `u_empty_gaps` (from absent `Rule30GateTrap.lean`) is REMOVED unconditionally from the repository definitions (`drv`, `altCol`, `empty`, `u`, `recon`, `zrow`, `Psi`) in core Lean 4.35.0.**
- **Two independent kernel-verified Lean 4 proofs** in `scratch/survivor_campaign_20261116/D_gap_law_local/` establish the full `{3, 5}` gap law from `s = 146` onward with zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`, zero `Classical.choice`, and axioms `[propext, Quot.sound]` only:
  1. [UAllGaps35.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/UAllGaps35.lean) (`11.44s` via `lake.exe env lean`, `exit=0`, zero errors, zero warnings): packed-`Nat` bitfield evaluator (`rowNat 293`) + `TrapCert` (`1,727` states) verified via `decide +kernel`, plus [RecurrenceHookupCheck.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/RecurrenceHookupCheck.lean) (`exit=0`) directly instantiating `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps`.
  2. [Rule30GateTrapLocal.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/Rule30GateTrapLocal.lean) (`64.44s` via `lake.exe env lean`, `exit=0`, zero errors, zero warnings): pure `List Bool` row evaluator (`runRows 0 293`) + 10 compressed binary `Trie`s (`1,727` states) verified via `by decide` (without `+kernel`), proving `u_empty_146`, `u_empty_gaps_step`, `u_empty_gaps`, `u_no_adjacent_black`, `u_empty_black_next_white`, and `recon_4_odd_false`.
- **Weak spacing (`∀ R s, u R s = true → u R (s + 1) = false`) requires NO trap at all**: it is proved in a few lines directly from `rule`, `altCol`, and `drv` (OR-saturation at column `1`) for **every** right half `R` and **every** `s : Nat` (`u_next_false_of_true_all` in `UAllGaps35.lean`; `u_no_adjacent_black` in `Rule30GateTrapLocal.lean`), rendering `recon survivorDriver 4 (2 * s + 1) = false` unconditional for all `s : Nat` (including all `s ≥ 146`).
- **Sharpness of `w = 16` independently verified across `t₀ ∈ {293, 301, 311}`**: every width `w ∈ 1..15` admits an explicit, independently re-verified counterexample inflow sequence at column `w + 1` that breaks the `{3, 5}` gap law. At `w = 16`, arbitrary column-`17` inflow collapses into a closed invariant of `1,727` states (`t₀ = 293`), `1,615` states (`t₀ = 301`), and `1,570` states (`t₀ = 311`, the unique sink SCC, which is also the minimum closed invariant over `t₀ ∈ [293, 600]`).

---

## 1. Candidate Status Table

### 1.1 PROVED Candidates (Lean 4.35.0 Kernel-Verified)

All verified via `C:\Users\walla\.elan\toolchains\leanprover--lean4---v4.35.0\bin\lake.exe env lean <file> < NUL` (and `lean.exe` with `LEAN_PATH` for `RecurrenceHookupCheck.lean`), with zero `sorry` and axioms `[propext, Quot.sound]`:

| Candidate | Status | Exact Lean Symbol & File | `#print axioms` |
|---|---|---|---|
| Universal weak spacing (any `R`, any `s`) | **PROVED** | `Rule30UAllGaps35.u_next_false_of_true_all` ([UAllGaps35.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/UAllGaps35.lean)) / `Rule30GateTrapLocal.u_no_adjacent_black` ([Rule30GateTrapLocal.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/Rule30GateTrapLocal.lean)) | `[propext, Quot.sound]` |
| Base black cell at `s = 146` | **PROVED** | `u_empty_146 : u empty 146 = true` (both modules) | `[propext, Quot.sound]` |
| Local `{3, 5}` gap step (`s ≥ 146`) | **PROVED** | `Rule30UAllGaps35.u_empty_gaps` / `Rule30GateTrapLocal.u_empty_gaps_step` | `[propext, Quot.sound]` |
| Combined consecutive-black `{3, 5}` gap law | **PROVED** | `Rule30GateTrapLocal.u_empty_gaps` / `Rule30UAllGaps35.u_empty_consecutive_gap_3_or_5` + `u_empty_black_after` | `[propext, Quot.sound]` |
| Weak & two-step spacing (`s ≥ 146`) | **PROVED** | `Rule30UAllGaps35.u_empty_weak_spacing`, `u_empty_spacing_two` / `Rule30GateTrapLocal.u_empty_black_next_white` | `[propext, Quot.sound]` |
| Unconditional depth-4 odd vanishing | **PROVED** | `Rule30UAllGaps35.recon_4_odd_false_unconditional` (`146 ≤ s`) / `Rule30GateTrapLocal.recon_4_odd_false` (all `s : Nat`) | `[propext, Quot.sound]` |
| Direct `RecurrenceTarget` hookup | **PROVED** | `Rule30RecurrenceHookup.recon_4_odd_false_hookup` ([RecurrenceHookupCheck.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/RecurrenceHookupCheck.lean)) | `[propext, Quot.sound]` |

Exact `#print axioms` output from [log_uallgaps35_verify.txt](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/log_uallgaps35_verify.txt):
```
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_next_false_of_true_all' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_146' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_gaps' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_weak_spacing' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_spacing_two' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_consecutive_gap_3_or_5' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.u_empty_black_after' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30UAllGaps35.recon_4_odd_false_unconditional' depends on axioms: [propext, Quot.sound]
```

Exact `#print axioms` output from [log_hookup_verify.txt](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/log_hookup_verify.txt):
```
'Rule30RecurrenceHookup.recon_4_odd_false_hookup' depends on axioms: [propext, Quot.sound]
```

Exact `#print axioms` output from [log_lean_final.txt](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/log_lean_final.txt):
```
'Ruliology.CellularAutomata.Rule30GateTrapLocal.u_no_adjacent_black' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30GateTrapLocal.u_empty_black_next_white' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30GateTrapLocal.recon_4_odd_false' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30GateTrapLocal.u_empty_146' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30GateTrapLocal.u_empty_gaps_step' depends on axioms: [propext, Quot.sound]
'Ruliology.CellularAutomata.Rule30GateTrapLocal.u_empty_gaps' depends on axioms: [propext, Quot.sound]
```

### 1.2 COUNTEREXAMPLE Candidates (Abstract Strip System for `w ≤ 15`)

All widths `w ∈ 1..15` fail under arbitrary column-`(w + 1)` inflow for `t₀ ∈ {293, 301, 311}`. Each counterexample inflow was independently re-verified by explicit Rule 30 grid simulation ([verify_all_data.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/verify_all_data.py) and [audit_and_verify.py](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/audit_and_verify.py)):

| Width `w` | Start `t₀` | Status | Violating Inflow (independently re-verified) |
|---|---|---|---|
| `w = 15` | `t₀ = 293` (`s = 146`) | **COUNTEREXAMPLE** | Length `108`: `000000000100000000000000011000010001000010000000000000010100000000000000101000000000000000000000000000000000` (emits gap `2` at `s = 198 → 200`, `t = 401`) |
| `w = 15` | `t₀ = 301` (`s = 150`) | **COUNTEREXAMPLE** | Length `100`: `0100000000000000011000010001000010000000000000010100000000000000101000000000000000000000000000000000` (emits gap `2` at `s = 198 → 200`, `t = 401`) |
| `w = 15` | `t₀ = 311` (`s = 155`) | **COUNTEREXAMPLE** | Length `100`: `0000010001000010010100010001000010000000000000010100000000000000101000000000000000000000000000000000` (emits gap `2` at `s = 203 → 205`, `t = 411`) |

- **Why `w = 16` is sharp** ([w15_counterexample_audit.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/w15_counterexample_audit.json)): projecting the `w = 16` traps onto columns `1..15` yields `978` states (`t₀ = 293`) and `916` states (`t₀ = 301`). Both `w = 15` counterexamples (`t₀ = 293` and `t₀ = 301`) exit that projection at `t = 330` (`st15 = 011000101101101`, `par = 0`, `c = 2`), which arbitrary column-`16` inflow can reach in `w = 15` but `w = 16` forbids. (In `u empty`, those `w = 15` counterexample inflows are unrealizable.)

### 1.3 UNRESOLVED Campaign Question

- **Q (`GapForces3A`) / `CQ01Empty`**: **UNRESOLVED** (outside Approach D's scope). Approach D removes Assumption `u_empty_gaps` unconditionally; whether the `{3, 5}` gap law + `d(2s) = true` forces `3A` (unbounded row-1 `010`) remains the campaign's open question.

---

## 2. Assumptions Removed / Hypotheses Eliminated

1. **Upstream assumption `u_empty_gaps` (`Rule30GateTrap.lean`, listed as unverified beyond `s = 20000` in `FACT_SHEET.md`) — ELIMINATED.**
   - Proved directly from `drv`, `altCol`, `empty`, and `u` in both [UAllGaps35.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/UAllGaps35.lean) and [Rule30GateTrapLocal.lean](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/Rule30GateTrapLocal.lean).
2. **Hypothesis `hgap` of `Rule30RecurrenceTarget.recon_4_odd_false_of_gaps` — ELIMINATED.**
   - `recon survivorDriver 4 (2 * s + 1) = false` is now proved unconditionally (`recon_4_odd_false_unconditional` for `146 ≤ s`, `recon_4_odd_false_hookup` via `RecurrenceTarget.lean`, and `recon_4_odd_false` for all `s : Nat`).
   - `u_next_false_of_true_all` / `u_no_adjacent_black` shows the underlying `v s = true → v (s + 1) = false` step holds unconditionally for **any** right half `R` and **any** `s : Nat` via width-`1` OR-saturation.

---

## 3. BFS Sizes per Width `w` (`w = 1..20`) and Invariants Found

### 3.1 `{3, 5}` Gap Law (`law = "gap"`) for `t₀ = 293` (`s = 146`), `t₀ = 301` (`s = 150`), and `t₀ = 311` (`s = 155`)

From [bfs_summary_w1_20.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/bfs_summary_w1_20.json), [bfs_gap_t293_w1-20.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/bfs_gap_t293_w1-20.json), and [bfs_gap_t301_w1-20_complete.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/bfs_gap_t301_w1-20_complete.json):

| `w` | `t₀ = 293` | `t₀ = 301` | `t₀ = 311` |
|---:|---|---|---|
| 1 | VIOLATION (explored `5`, len `4`) | VIOLATION (explored `4`, len `2`) | VIOLATION (explored `3`, len `2`) |
| 2 | VIOLATION (explored `8`, len `4`) | VIOLATION (explored `5`, len `2`) | VIOLATION (explored `17`, len `8`) |
| 3 | VIOLATION (explored `30`, len `10`) | VIOLATION (explored `20`, len `6`) | VIOLATION (explored `30`, len `8`) |
| 4 | VIOLATION (explored `47`, len `10`) | VIOLATION (explored `47`, len `12`) | VIOLATION (explored `47`, len `14`) |
| 5 | VIOLATION (explored `66`, len `14`) | VIOLATION (explored `70`, len `16`) | VIOLATION (explored `70`, len `18`) |
| 6 | VIOLATION (explored `91`, len `14`) | VIOLATION (explored `108`, len `32`) | VIOLATION (explored `108`, len `28`) |
| 7 | VIOLATION (explored `140`, len `14`) | VIOLATION (explored `173`, len `32`) | VIOLATION (explored `173`, len `28`) |
| 8 | VIOLATION (explored `114`, len `14`) | VIOLATION (explored `284`, len `38`) | VIOLATION (explored `284`, len `38`) |
| 9 | VIOLATION (explored `348`, len `40`) | VIOLATION (explored `344`, len `38`) | VIOLATION (explored `344`, len `54`) |
| 10 | VIOLATION (explored `544`, len `40`) | VIOLATION (explored `425`, len `38`) | VIOLATION (explored `424`, len `54`) |
| 11 | VIOLATION (explored `700`, len `66`) | VIOLATION (explored `667`, len `58`) | VIOLATION (explored `664`, len `84`) |
| 12 | VIOLATION (explored `1,099`, len `66`) | VIOLATION (explored `1,019`, len `74`) | VIOLATION (explored `1,008`, len `84`) |
| 13 | VIOLATION (explored `1,756`, len `66`) | VIOLATION (explored `1,629`, len `84`) | VIOLATION (explored `1,618`, len `84`) |
| 14 | VIOLATION (explored `2,589`, len `82`) | VIOLATION (explored `2,505`, len `90`) | VIOLATION (explored `2,487`, len `94`) |
| 15 | VIOLATION (explored `3,768`, len `108`) | VIOLATION (explored `3,745`, len `100`) | VIOLATION (explored `3,728`, len `100`) |
| **16** | **CLOSED `1,727`** (`1,665` raw) | **CLOSED `1,615`** (`1,554` raw) | **CLOSED `1,570`** (`1,518` raw) |
| 17 | CLOSED `2,709` (`2,625` raw) | CLOSED `2,610` (`2,540` raw) | CLOSED `2,586` (`2,518` raw) |
| 18 | CLOSED `4,422` (`4,321` raw) | CLOSED `4,333` (`4,243` raw) | CLOSED `4,303` (`4,215` raw) |
| 19 | CLOSED `6,801` (`6,681` raw) | CLOSED `6,668` (`6,561` raw) | CLOSED `6,622` (`6,515` raw) |
| 20 | CLOSED `11,074` (`10,950` raw) | CLOSED `10,875` (`10,773` raw) | CLOSED `10,823` (`10,721` raw) |

### 3.2 Weak Spacing (`law = "weak"`) at `t₀ = 293` (`w = 1..20`)

From [bfs_weak_t293_w1-20.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/bfs_weak_t293_w1-20.json): `violation = false` for all `w ∈ 1..20`, with closed sizes:
`[5, 9, 16, 26, 45, 79, 137, 233, 403, 698, 1208, 1577, 2452, 4015, 6085, 1665, 2625, 4321, 6681, 10950]`.
(Notice the 3.65× drop from `6,085` at `w = 15` to `1,665` at `w = 16`, matching `distinct_mask_par = 1,665` of the full gap trap!)

### 3.3 Minimal Invariants & Trap Structure (`w = 16`)

From [trap_structure_summary.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/trap_structure_summary.json), [explore_traps.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/explore_traps.json), and [log_inspect_mechanism.txt](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/log_inspect_mechanism.txt):

- **Smallest width**: `w = 16` (`w ≤ 15` fail).
- **Smallest closed `(st, par, c)` invariant containing `start(t₀)`**:
  - At `t₀ = 293` (`s = 146`): `1,727` states (unique minimal forward-closed set from `t₀ = 293`; `157` transient singleton SCCs + `1` unique sink SCC of size `1,570`).
  - At `t₀ = 301` (`s = 150`): `1,615` states (`45` transient singletons + the same `1,570`-state sink SCC).
  - Across `t₀ ∈ [293, 600]`, the minimum closed size is **`1,570`** achieved starting at **`t₀ = 311`** (`s = 155`), where the actual `drv altCol empty` trajectory first enters the unique `1,570`-state sink SCC (`1,518` raw `(st, par)` states; `52` raw states admit two `c`-values `{(1,3), (2,4)}`).
  - In `t₀ = 293`: `929 / 1,727` states (`53.8%`) have `succ(x = 0) == succ(x = 1)` (column `16 = 1` absorbs column `17` via Rule 30's OR saturation), and `875 / 875` (`100%`) of even-time states have column `1` at the next step independent of `x` (`rule 1 (c1) (c2)` does not read `x` for `w = 16 > 2`).
  - Unlike `Rule30Ether.ether_wall_trap`, no column `1..16` is constant or frozen to an ether column (all 16 bits take both `0` and `1` and can diverge from a common ancestor inside the trap).
  - Data artifacts saved: [actual_windows_t290_450.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/actual_windows_t290_450.json), [invariant_W16_T293_1727.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/invariant_W16_T293_1727.json), [invariant_W16_T311_1570.json](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/survivor_campaign_20261116/D_gap_law_local/invariant_W16_T311_1570.json).

---

## 4. What the Next Round Should Do Differently

1. **Treat `u_empty_gaps` and `recon survivorDriver 4 (2 * s + 1) = false` as proved facts** (import `UAllGaps35` or `Rule30GateTrapLocal` rather than carrying `Rule30GateTrap` as an assumption).
2. **Use the `1,570`-state sink automaton (not only the `{3, 5}` projection) if `{3, 5}` gaps turn out to be insufficient for `GapForces3A`:** `u empty` for `t ≥ 311` is constrained to a concrete `1,570`-state directed graph (and for `t ≥ 293` to the `1,727`-state trap), which is vastly tighter than an arbitrary `{3, 5}` gap sequence (`p(20) = 553` in actual `u empty` vs exponential in arbitrary `{3, 5}`). Coupling the `1,570`-state trap directly to the anti-diagonal `recon` recurrence (`D_n`) is a natural next check if the bare `{3, 5}` gap game leaves loopholes.
3. **For kernel-checked finite-automaton proofs in Lean 4, prefer `TrapCert` packed-`Nat` bitfields + `decide +kernel` (`11.44s` in `UAllGaps35.lean`) over `List Bool` + `decide` (`64.44s` in `Rule30GateTrapLocal.lean`)**, and avoid `Nat` bitwise operators (`^^^`, `|||`, `&&&`) inside plain `by decide` (which trigger bit-by-bit `Nat.bitwise` kernel recursion and hit `maxRecDepth` around `293` steps).
