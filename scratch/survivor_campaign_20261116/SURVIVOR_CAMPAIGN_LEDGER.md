# Survivor Campaign Ledger — question, budget, stopping rule, eliminations

## Stated question (single)
**Q (GapForces3A).** Does the survivor gap law (from some index S, consecutive black cells of `v = u empty` are at distance 3 or 5), together with the unconditional skeleton `d(2s) = true, d(2s+1) = ¬v(s)`, force **3A**? 3A means row-1 `010` occurs at arbitrarily large depth for the driver `d = alt(¬v)`.

| Outcome | Consequence |
|---|---|
| **YES**, proved, plus a local proof of `u_empty_gaps` | `CQ01Empty` follows through the already-compiled `cq01Empty_of_recurrence` |
| **NO**: an exact gap-law `v` whose row 1 provably avoids `010` from some depth on | Every "gap law suffices" route is eliminated; a 3A proof must use more of `v` than the gap law |
| **UNRESOLVED** | Record the sharpest exact statement and the specific obstacle |

Every round must leave each candidate as exactly one of: **proved**, **exact counterexample**, or **explicitly unresolved**.

## Budget & Cloud Compute Infrastructure (Verified State)
- **Round 1 (Completed locally):** 4 `self` agents (`A`, `B`, `C`, `D`), local CPU and local Lean 4.35.0.
- **Wave 1+ Frontier Cloud Mode (Deployed & Executed on Modal):**
  - **`gemma4-swarm-survivor-12` (Modal H100 FP8, `ap-qK1hSXMwiUbzIyWp7O2Swx`):** Dedicated 12-agent Swarm clone (`google/gemma-4-26B-A4B-it`, `MAX_CONCURRENCY=16`, `max_containers=1`, mounting pre-cached `gemma4-weights-cache`). Separate from `gemma4-swarm-engine` (`ap-TSBIFInUa0tRh1F5p73pjV`), which hosted Round 2's 12-slot `M_modal_12agent_round2` campaign.
  - **`rule30-survivor-frontier-compute` (Modal 16 vCPU / 64 GB RAM, `ap-VEnHUC7xcd0BmD7P2xxsOd`) & `rule30-sink1570-lean-verify` (`ap-aC6zNvRvZXXFsLC73u6uV7`):** Pre-built Lean `4.35.0` + `Ruliology` image running `track1_trap_forbidden_words_and_verify`, `track2_sideways_k120_discovery`, and Round 2 self-contained Linux verification of `Sink1570RenormBridge.lean` and `UAllGaps35.lean`.
  - **`rule30-central-hub-and-lean-referee` (`ap-RB8KhWrxXvfkVIMdIcT2rM`, 4x A10G GPUs + `/hub` volume):** Multi-model ensemble contest & `lean4_internal_referee`, evaluated under isolated prefix `gemma4-frontier-12` (never evaluating on `>= 80,000` holdout).
  - **Docker Desktop / Docker Offload check:** Docker Desktop GUI launched cleanly; `docker offload start --timeout 18s` exited with `no accounts available for Docker Offload`; local `dockerDesktopLinuxEngine` pipe absent (`docker_desktop_exe_exists=False` in Round 2 audit); Modal handled all GPU & Lean 4 cloud compute.
  - **Archive Expansion (`F:\SIA_Offload`):** Expanded all 7 Wave-1 zip archives (`EXPANSION_MANIFEST_20261116.json`, `51` non-`node_modules` hits) plus 9 remaining installers / 11 nested extractions (`unpacked_expansion_and_prior_art_audit.json`, `zi4FXT9G.zip` confirmed incomplete 9,641-byte stub); zero hidden Rule30/CQ01 modules found.

## Stopping rule
1. Stop as soon as Q is resolved. A proof must compile in Lean with an axiom audit; a counterexample must be re-verified along an independent second computation path.
2. A round that eliminates no hypothesis and removes no assumption forces the next round to replace the unproductive approaches. The same prompt is never repeated.
3. Two consecutive rounds with no eliminations and no assumptions removed: stop and report Q as **unresolved**, with the sharpest statement reached.

## Progress metric
Progress counts only as **hypotheses eliminated** or **assumptions removed**. Theorem counts, receipts, and test passes do not count.

## Prior-Work & Upstream 206-Module Literature Deduplication (`upstream/main` `556e832` & `/hub` Corpus)
| Source | Prior Result / Known Dead End (Walls B1–B5) | Impact on Campaign |
|---|---|---|
| `Rule30ZeroBoundaryBarriers.lean`, `Rule30PeriodTwoSideways.lean` | **Wall B1 (`no_finite_abstract_ranking`, `no_finite_abstract_ranking_coupled`)**: No finite-abstraction ranking decreases at every double step | Never chase fixed-width strip/local/edge-DFA ranking proofs |
| `Rule30CoupledGerms.lean`, `Rule30DividedDifference.lean` | **Wall B2 (`complete_near_wall`)**: Left-only near-wall abstractions & gauge-blind local perturbations fail | Use bilateral coupling / left-edge propagation |
| `Rule30SpacingGapCounterexample.lean`, `THE_010_DOOR.md` | **Wall B3 (`gate31`)**: Period-31 word (`3^7 5^2`) and row-1 `010` gap growth (`max_gap = 93` at depth `993,829`) refute any uniform bounded `010` gap | Use cofinality or finite-word trap exclusions instead |
| `Rule30SpacingRenormalization.lean` | **Wall B4 (`u_empty_transform_not_spaced`)**: 8-column spacing renormalization cannot iterate a second time (`35`→`5`, `53`→`3`) | Do not attempt iterated spacing renormalization |
| `/hub` & `Nomic v1.5 + Qdrant` refutations | **Wall B5**: Modular-phase snooping (e.g., `t % 64 == 15`) fails out-of-sample on `>= 30,000` Confirmation | Filter all DSL candidates against `HybridNomicQdrantMemory` + out-of-sample Conf split |
| `Automata/paper_trader/.../research_mesh_report.json` | Sideways `k=1..74` Level 1–5 hierarchy + rare `r19` at `s = 34,385` (`p(n) ≈ 3n` to `120k`) | Extended to `k=1..120` strictly under `< 60,000` exposure guard |

## Round 0, Round 1, Wave 1, & Round 2 — Eliminations and Removed Assumptions
| # | Item | Status | Basis |
|---|---|---|---|
| E0.1–E0.5 | H2≡CQ01Empty, H1=3A, old `uempty.py`, low complexity/Sturmian, mutagen | **Eliminated** (Round 0) | `survivor_ground_truth.py`, `CRYSTAL_TEST.md`, `RecurrenceTarget.lean` |
| **A0.1** | `u_empty_gaps` (`{3,5}` gap law) & `hgap` of `recon_4_odd_false_of_gaps` | **REMOVED (PROVED in Round 1 + re-verified Modal Linux `4.0s`)** (`sha256: e46cfe89629c3153f44aa1514f6f83c2ba226842669ea3313f2957e71b03a103`) | [`D_gap_law_local/UAllGaps35.lean`](D_gap_law_local/UAllGaps35.lean), [`M_modal_12agent_round2/modal_lean_verify.json`](M_modal_12agent_round2/modal_lean_verify.json) |
| E1.1–E1.6 | Skeleton-only `(1110)^∞`, `{2,3}`, `{3,4}`, `f1000`, `P<=60` periodic `{3,5}`, `w_crit`, `3^∞` any prefix, `{4,5}`, `{4,7}`, free-112 | **Eliminated (Lean/3-path)** (Round 1) | `A_periodic_exact/{CertCounterexampleFree112.lean, CertCounterexamplesB.lean, CertWord3AnyPrefix.lean}`, `C_sofic_transfer/SoficTransfer.lean`, [`A_periodic_exact/lean_extra_certs_verify.log`](A_periodic_exact/lean_extra_certs_verify.log) |
| **A1.1** | **Absence of `3-3` and `3-5-5-3` in `u empty` (`s >= 155`) & unconditional exclusion of `gate31` (Wall B3 periodic model)** | **REMOVED / PROVED (Track 1, Modal Lean 4.35.0 + local `lake env lean`)**: Verified on `w=16` (`1,570`-state closed trap from `t0=311`, `s=155`, `c0=1`, `m0=38682`; note transient `3-3` ends at `151->154->157`) with 4-bit tag invariant `{0:init/after5, 1:after3, 2:after35, 3:after355}`. Theorems `u_empty_no_33`, `u_empty_no_3553`, `gate31_excluded_from_u_empty` (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`/`ofReduceBool`). Word censuses also confirmed closed at `W=17` (`2,586` states) & `W=18` (`4,303` states) | [`modal_swarm_12/UTrapForbiddenWords.lean`](modal_swarm_12/UTrapForbiddenWords.lean), `UTrapForbiddenWords_Standalone.lean`, [`modal_swarm_12/track1_trap_report.json`](modal_swarm_12/track1_trap_report.json) |
| **A1.2** | **Missing upstream `Rule30SpacingRenormalization` (`recon_translate_8`, `finite_transfer_8`) + single-pass 3-mask `no-'33'`/`no-'3553'` bridge to `CQ01Empty`** | **REMOVED / PROVED (Round 2, local Windows `19.38s` + Modal Linux `24.02s`, `EXIT=0`)**: Self-contained Stage-1 renormalization (`recon_8_even_of_spaced`, `recon_9_of_spaced`, `recon_10_of_spaced`, `recon_translate_8`, `finite_transfer_8`), 3-mask certificate (`pAfter3`=536, `pAfter35`=1018, `pAfter355`=663) proving `u_empty_no_gap33`, `u_empty_no_gap3553`, `sinkGate_spaced`, `sinkGate_no33`, `sinkGate_no3553`, `eventuallyAllBlack_imp_rowZeroFinite_shift`, and `CQ01Empty` reductions (`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`) | [`M_modal_12agent_round2/Sink1570RenormBridge.lean`](M_modal_12agent_round2/Sink1570RenormBridge.lean), [`M_modal_12agent_round2/lean_verify.log`](M_modal_12agent_round2/lean_verify.log), [`M_modal_12agent_round2/modal_lean_verify.json`](M_modal_12agent_round2/modal_lean_verify.json) |
| **E2.1** | **"Sideways GF(2) quadratic Level-5+r19 closure holds indefinitely for large `k`"** | **Eliminated (Track 2, `< 60,000` Guard)**: Exact Val `[170, 29900]` (`val_mism = 0`) holds for `k = 1..77` (+ `78e`); at `k = 78o`, genuine algebraic degree escalation begins (`first_val_fail_before_adapt_k = 78`), adding `104` terms (`51` quad + `53` cubic) up to `k=120` with `82/240` column-parity slices still nonzero (`final_rank = 324/374`, `first_conf_fail_k = 52`). Universal identities (`w2_eq_u_both_parities`, `w3_exact_universal`, `w4_exact_universal`, `law_b_one_step_bridge`, `syzygy_q_adj_vanishes_of_no33`, `syzygy_q_p11_overlap`, `law_c_nine_step_telescope`) kernel-verified (`exit=0`) | [`modal_swarm_12/SidewaysIslandTheorems.lean`](modal_swarm_12/SidewaysIslandTheorems.lean), [`modal_swarm_12/track2_sideways_k120_report.json`](modal_swarm_12/track2_sideways_k120_report.json) |
| **E2.2** | **"No `'33'` / `'3553'` restores `Spaced (transform G)` or collapses Stage-2 `recon` (`k=10..20`) to a constant window / LFSR" (Gemma-4 Round 2 W1, W2, W3, W5)** | **Eliminated (Round 2 Shards 4–6 & Wall B4)**: `k9_vs_transformG_mismatches = 0` across all `140` `Sink1570` `S_LEN=52` prefixes, and minimal dependency window spans continue growing monotonically with `k` | [`M_modal_12agent_round2/modal_c_sat_12shards_results.json`](M_modal_12agent_round2/modal_c_sat_12shards_results.json) |
| **E2.3** | **"Forbidding `'33'` and `'3553'` caps maximum row-0 white run `< 17`" (Gemma-4 Round 2 W4)** | **Eliminated (Round 2 Shard 2)**: Periodic `L_sink` cycle `[3,5,5,5]` (`L=18, P=36, λ=1,880,784`) hits `max_white_row0 = 18 >= 17` (though `0` `010`-avoiding witnesses; `cnt010_r1 = 235918`) | [`M_modal_12agent_round2/modal_c_sat_12shards_results.json`](M_modal_12agent_round2/modal_c_sat_12shards_results.json) |

## Round & Wave Execution Log

### Round 1 — Completed (`A`, `B`, `C`, `D`)
- Completed local proofs and eliminations (`UAllGaps35.lean`, `RecurrenceHookupCheck.lean`, `SoficTransfer.lean`, `CertWord3AnyPrefix.lean`, `CertCounterexamplesB.lean`, `CertCounterexampleFree112.lean`).

### Wave 1 — Frontier Cloud Execution (`modal_frontier_compute.py` + `gemma4-swarm-survivor-12` + `modal_central_hub.py`)
1. **Track 1 (`modal_frontier_compute.py --track 1`, Modal 16 vCPU / 64 GB RAM + local `lake env lean`):**
   - `W=16` (`1,570` states, `21,793` DFA states), `W=17` (`2,586` states, `32,434` DFA states), `W=18` (`4,303` states, `43,099` DFA states) — all `closed = True`, showing identical forbidden word counts (`len 2`: `33`; `len 3`: `333, 335, 533`; `len 4`: `9/16` forbidden including `3553`).
   - `UTrapForbiddenWords.lean` (`46.02s` on Modal + local `lake env lean` `exit=0`) and `UTrapForbiddenWords_Standalone.lean` (`44.02s` on Modal): BOTH `referee_passed = True`, zero `sorryAx`, zero `Lean.ofReduceBool`.
2. **Track 2 (`modal_frontier_compute.py --track 2`, Modal 16 vCPU / 64 GB RAM + local `lake env lean`, `354.8s`):**
   - Generated `u` strictly up to `s = 60,100` (`Val [170, 29900]`, `Conf [30000, 59900]`, `>= 80,000` holdout untouched).
   - Verified `k=1..77` closure under Level-5+r19 (`val_mism = 0`), `first_conf_fail_k = 52` (`k=52o`, `conf_mism = 1`), and cubic/higher-degree onset at `k = 78o` (`val_mism = 435` before adapt; `51` extra quads + `53` cubics added across `k=78..120`, `82` column-parity slices remaining nonzero out of `240`).
   - `SidewaysIslandTheorems.lean` & `SidewaysIslandTheorems_Standalone.lean` BOTH `referee_passed = True` on Modal + local `lake env lean` `exit=0` (`0` axioms / `[propext]`).
3. **12-Agent Gemma-4 H100 Swarm (`run_12agent_frontier_train.py`, `462.09s` total, `19.318s` Round-1 H100 inference `~$0.0212` for `38,196` tokens):**
   - **Squad 1 & 2 (`agent_01`–`agent_08`, standalone Lean proposals + Round-2 repair on H100):** `0/8` passed `/hub/lean4_internal_referee` (`agent_01, 03, 04, 05` emitted `sorry`; `agent_06` hit `sorryAx`; `agent_02, 07, 08` hit Lean type/tactic errors). Logged transparently without spin.
   - **Squad 3 (`agent_09`–`agent_12`, DSL + Nomic gate -> `/hub/arena_workspace`, `finalize_best=False`):** Round 1 had 4 validator rejections; Round-2 repair produced **3 valid Gemma-4 DSL specs** (`rule30_cofinality_trap_v1` x2, `rule30_cofinality_trap_avoidance`), verified cleanly on `/hub` (`LEDGER_VERIFY: ok, 18 entries`, `val acc = 0.96385`, `gap-3/5 calls = 0.8314`, vs existing leader `p1_driven_switch_backoff_r00_mv4` at `0.972625`).
4. **4-GPU A10G Central Hub Contest (`modal_central_hub.py --action run --prefix gemma4-frontier-12 --model-select all-ensemble --problem all --n 12000`):**
   - `rule30_center`: `bitnet_stripped_8clones` `acc=0.5170` (`z=+2.63`), `ctx_24` `0.50719` (`z=+1.13`).
   - `rule30_driven_u`: `ctx_24` `0.97204` (`z=+73.83`), `res_interior_0.44` & `meta_hybrid_tweaked` `0.9720`, `level3_sparse_algebra` & `bitnet_stripped_8clones` `0.9645`, `tph_20block_L5` `0.96117`, `tph_20block_quantum140` `0.86517`.
   - `periodic_257`: `ctx_24`, `res_interior_0.44`, `tph_20block_L5` all `1.0000`.
   - `prng_fair` control: `0.48986..0.5130` (`z ∈ [-1.59, +2.01]`).
   - Both internal Lean referee checks (`round_gemma4-frontier-12_20261117T005243Z_certificate.lean` & `FrontierSelection.lean`) passed `PASS=True` (`5.01s`, zero axioms, zero forbidden tokens), causality diff `0.0`, and `gemma4-frontier-12` passed the benefit gate (`promoted=True`) without ever touching `>= 80,000` holdout.

### Round 2 — Renormalization Bridge, 12-Shard Modal C/SAT Sweep, & 12-Slot Gemma-4 Audit (`M_modal_12agent_round2/`)
1. **Lean `4.35.0` Dual Verification (`verify_sink1570_modal.py` -> [`modal_lean_verify.json`](M_modal_12agent_round2/modal_lean_verify.json) + local [`lean_verify.log`](M_modal_12agent_round2/lean_verify.log)):**
   - [`Sink1570RenormBridge.lean`](M_modal_12agent_round2/Sink1570RenormBridge.lean): **local Windows `EXIT=0` (`19.38s`, 0 warnings)** and **Modal Linux `EXIT=0` (`24.02s`, `sha256: ad0e6a1c2feb8936c230f7183b762a81b1f48040b8edad6381ed4c1cc6d5eea5`, `Linux-4.19.0-gvisor-x86_64-with-glibc2.36`)**; [`UAllGaps35.lean`](D_gap_law_local/UAllGaps35.lean) re-verified on **Modal Linux (`4.0s`, `sha256: e46cfe89629c3153f44aa1514f6f83c2ba226842669ea3313f2957e71b03a103`)**.
   - Single-pass 3-mask check (`pAfter3`=536, `pAfter35`=1018, `pAfter355`=663) certifies `u_empty_no_gap33`, `u_empty_no_gap3553`, `sinkGate_spaced`, `sinkGate_no33`, `sinkGate_no3553`; self-contained `recon_translate_8` proves `recon (boundary G) (m + 9) t = recon (boundary (transform G)) (m + 1) t` (catching that `recon (boundary G) 8 t = false` holds only at even `t`, while odd `t` is absorbed by `boundary (transform G) (2r+1) = true`); reduces `CQ01Empty` to `UnboundedRow1Black (boundary sinkGate)`, `Unbounded010 (boundary sinkGate)`, `UnboundedRow1Black (boundary (transform sinkGate))`, and `Unbounded010 (boundary (transform sinkGate))`.
2. **12 Parallel Modal C / PySAT `CaDiCaL195` Shards (`79.75s` wall time, [`modal_c_sat_12shards_results.json`](M_modal_12agent_round2/modal_c_sat_12shards_results.json)):**
   - **Shard 10 (`0.22s`)**: Minimal forbidden gap words up to `k = 18` in `Sink1570` are **only `["33", "3553"]`** (`9`-state exact subset DFA, `lambda_per_gap = 1.5128764`, `0.59729412` bits/gap, `lambda_per_s_step = 1.096164`, `0.13246366` bits/`s`-step).
   - **Shard 11 (`2.27s`)**: `200,000`-tick (`S = 100,000`) audit — `0` mismatches vs `S20000` / `recon(k=1..28)`, `0` exits from `Sink1570` in `t ∈ [311..200000]`, `21,398` gaps all in `[3, 5]`, `count_33_from_s155 = 0`, `count_3553_from_s155 = 0`; on `sinkGate` (`K = 60,000`), `max_white_row0 = 16`, `max_black_row0 = 14`, `29,849` row-1 blacks, `7,594` row-1 `010`s (`max_gap = 64`), tail factor complexity `p(20) = 32`.
   - **Shards 0–3**: Decided periodic `L_sink` cycles (`[5]`, `[3,5]`, `[3,5,5,5]`) had `0` `010`-avoiding witnesses (`135/138` cycles `L <= 72` hit `λ > 20M` cap).
   - **Shards 7–9**: `CaDiCaL195` exact UNSAT extinction horizons identical across `Generic_35`, `L_sink`, and `Exact_Sink1570_k12`: `no_010_r1` `first_unsat_N = [14, 14, 29, 35, 35, 77]` for `D0 = [0, 8, 16, 24, 32, 48]` (`D0 = 64, 96` stayed `SAT` past `N = 95`); `row1_white` and `row0_white` `first_unsat_N = [6, 8, 12, 19]` (`unsat_K_depth = [8, 12, 20, 34]`) for `D0 = [0, 8, 16, 24]`.
   - **`EventuallyAllBlack` (`1^∞`) probe**: `eventuallyAllBlack_imp_rowZeroFinite_shift` proves in Lean that `EventuallyAllBlack a` implies shifted `RowZeroFinite (fun t => a (t + 1)) (W + 1)`. Exhaustive check over `r1[1..M]` on `0^∞` (`M <= 12`, unclipped cone `max_t + 10 = 90`) gives `surv@80 = 0` (`max_t <= 30` unspaced, `max_t <= 14` with `Spaced G`).
3. **12-Slot Gemma-4 26B-A4B H100 Audit ([`gemma4_12agents_round2.json`](M_modal_12agent_round2/gemma4_12agents_round2.json), `21.222s` GPU, `\$0.0233`, `38,454` tokens):**
   - Workers 1, 2, 3, 5 (`Stage-2 Spaced`/LFSR) and Worker 4 (`W_max < 17`) refuted by Shards 2 & 4–6 (`E2.2`, `E2.3`); Worker 10's `EventuallyAllBlack` proof had an invalid index swap (`recon d (k+1) 1 ≠ d(k+1)`); Workers 6–9, 11–12 remain `UNRESOLVED` heuristic sketches.

### Open Sharpest Frontier Question for Next Wave
- Can `CQ01Empty` (`¬ FinSupp (Psi empty)`) be resolved via `Sink1570RenormBridge.lean` by proving **`UnboundedRow1Black (boundary sinkGate)`** (or **`UnboundedRow1Black (boundary (transform sinkGate))`**) using the `{3, 5} \ {'33', '3553'}` `9`-state / `1,570`-state automaton (or its product with `SoficTransfer`'s `Z_odd` / `BAD5` transducer), or by constructing an infinite `010`-avoiding / row-1-white word inside `trapCert311`'s SFT past `Wall B4`?
