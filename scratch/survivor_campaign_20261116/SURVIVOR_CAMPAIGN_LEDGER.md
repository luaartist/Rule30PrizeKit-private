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
  - **`gemma4-swarm-survivor-12` (Modal H100 FP8, `ap-qK1hSXMwiUbzIyWp7O2Swx`):** Dedicated 12-agent Swarm clone (`google/gemma-4-26B-A4B-it`, `MAX_CONCURRENCY=16`, `max_containers=1`, mounting pre-cached `gemma4-weights-cache`). Separate from `gemma4-swarm-engine` (`ap-TSBIFInUa0tRh1F5p73pjV`), which along with `M_modal_12agent_round2` was left completely untouched.
  - **`rule30-survivor-frontier-compute` (Modal 16 vCPU / 64 GB RAM, `ap-VEnHUC7xcd0BmD7P2xxsOd`):** Pre-built Lean `4.35.0` + `Ruliology` image (`im-0MrJh5bvpJjwGim8ddVOgX`) running `track1_trap_forbidden_words_and_verify` and `track2_sideways_k120_discovery`.
  - **`rule30-central-hub-and-lean-referee` (`ap-RB8KhWrxXvfkVIMdIcT2rM`, 4x A10G GPUs + `/hub` volume):** Multi-model ensemble contest & `lean4_internal_referee`, evaluated under isolated prefix `gemma4-frontier-12` (never evaluating on `>= 80,000` holdout).
  - **Docker Desktop / Docker Offload check:** Docker Desktop GUI launched cleanly; `docker offload start --timeout 18s` exited with `✗ no accounts available for Docker Offload` (logged cleanly; Modal handled all GPU & Lean 4 cloud compute).
  - **Archive Expansion (`F:\SIA_Offload`):** Expanded all 7 zip archives cleanly (`errors=0`), written to `F:\SIA_Offload\Downloads_And_Installers\unpacked\EXPANSION_MANIFEST_20261116.json` (`51` non-`node_modules` hits, all DynoFlux/extension docs; `cygwin64_backup.tar.gz` untouched).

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

## Round 0, Round 1, & Wave 1 — Eliminations and Removed Assumptions
| # | Item | Status | Basis |
|---|---|---|---|
| E0.1–E0.5 | H2≡CQ01Empty, H1=3A, old `uempty.py`, low complexity/Sturmian, mutagen | **Eliminated** (Round 0) | `survivor_ground_truth.py`, `CRYSTAL_TEST.md`, `RecurrenceTarget.lean` |
| **A0.1** | `u_empty_gaps` (`{3,5}` gap law) & `hgap` of `recon_4_odd_false_of_gaps` | **REMOVED (PROVED in Round 1)** | `D_gap_law_local/UAllGaps35.lean` (`w=16`, `1,570`-state SCC from `t0=293`) |
| E1.1–E1.6 | Skeleton-only `(1110)^∞`, `{2,3}`, `{3,4}`, `f1000`, `P<=60` periodic `{3,5}`, `w_crit` | **Eliminated (Lean/3-path)** (Round 1) | `CertCounterexampleFree112.lean`, `CertCounterexamplesB.lean`, `SoficTransfer.lean`, `CertWord3AnyPrefix.lean` |
| **A1.1** | **Absence of `3-3` and `3-5-5-3` in `u empty` (`s >= 155`) & unconditional exclusion of `gate31` (Wall B3 periodic model)** | **REMOVED / PROVED (Track 1, Modal Lean 4.35.0 + local `lake env lean`)**: Verified on `w=16` (`1,570`-state closed trap from `t0=311`, `s=155`, `c0=1`, `m0=38682`; note transient `3-3` ends at `151->154->157`) with 4-bit tag invariant `{0:init/after5, 1:after3, 2:after35, 3:after355}`. Theorems `u_empty_no_33`, `u_empty_no_3553`, `gate31_excluded_from_u_empty` (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`/`ofReduceBool`). Word censuses also confirmed closed at `W=17` (`2,586` states) & `W=18` (`4,303` states) | `modal_swarm_12/UTrapForbiddenWords.lean`, `UTrapForbiddenWords_Standalone.lean`, `track1_trap_report.json` |
| **E2.1** | **"Sideways GF(2) quadratic Level-5+r19 closure holds indefinitely for large `k`"** | **Eliminated (Track 2, `< 60,000` Guard)**: Exact Val `[170, 29900]` (`val_mism = 0`) holds for `k = 1..77` (+ `78e`); at `k = 78o`, genuine algebraic degree escalation begins (`first_val_fail_before_adapt_k = 78`), adding `104` terms (`51` quad + `53` cubic) up to `k=120` with `82/240` column-parity slices still nonzero (`final_rank = 324/374`, `first_conf_fail_k = 52`). Universal identities (`w2_eq_u_both_parities`, `w3_exact_universal`, `w4_exact_universal`, `law_b_one_step_bridge`, `syzygy_q_adj_vanishes_of_no33`, `syzygy_q_p11_overlap`, `law_c_nine_step_telescope`) kernel-verified (`exit=0`) | `modal_swarm_12/SidewaysIslandTheorems.lean`, `track2_sideways_k120_report.json` |

## Round & Wave Execution Log

### Round 1 — Completed (`A`, `B`, `C`, `D`)
- Completed local proofs and eliminations (`UAllGaps35.lean`, `RecurrenceHookupCheck.lean`, `SoficTransfer.lean`, `CertWord3AnyPrefix.lean`, `CertCounterexamplesB.lean`).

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

### Open Sharpest Frontier Question for Next Wave
- Can `Q (GapForces3A)` be resolved either by combining the now kernel-verified `{3, 5}` + `no-33` + `no-3553` `W=16` (`1,570`-state) SFT grammar directly with `SoficTransfer`'s `Z_odd` / `BAD5` transducer product (testing whether the **product automaton** eliminates the `339`-step `Y`-survival trees that unrestricted `{3,5}` allowed!), OR by constructing an explicit infinite word inside `trapCert311`'s `1,570`-state SFT that avoids `010` forever?
