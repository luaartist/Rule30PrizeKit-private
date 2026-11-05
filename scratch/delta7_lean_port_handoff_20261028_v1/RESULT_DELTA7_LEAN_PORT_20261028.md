# Delta=7 Lean port — RESULT (2026-10-28, AGENT006)

## Verdict
`Delta7PortScratch.lean` compiles **EXIT=0** on BOTH local Windows and Modal
Linux, with `#print axioms` for all Delta=7 theorems showing only
`propext`, `Classical.choice`, `Quot.sound` — **no `sorryAx`**, and no
`sorry`/`native_decide`/`bv_decide`/custom axiom in the new §10 section
(grep-verified; the only `sorry`-string matches in the whole file are in the
original header comment "Zero `sorry`, Zero `native_decide`").

Delta=7 is now a **Lean-verified standalone-framework exclusion**
(`delta7_slice_complete_exclusion`, `delta7_branch_a_complete_exclusion`),
at the same verification level as Delta=5. The official `cell`/`Problem1`
bridge remains open and is NOT claimed.

## Deliverable
- File: `scratch/delta7_lean_port_handoff_20261028_v1/Delta7PortScratch.lean`
  (root `Rule30DeltaSliceCertificateChecker.lean` untouched, SHA-256
  `B4F4E981…BE1` unchanged; nothing pushed, nothing committed)
- Source SHA-256 (final): `BB4A6ECAA79BE0959775314E58B44738D54664A06EC97009413875F8B8A79014`
  (identical hash locally and in the Modal volume build record)

## What was built (packet obligations)
1. **Init/coverage**: `initD7Pair b` / `initD7Full b` exactly as proposed in
   the packet; `initD7Pair_valid`, `initD7Full_valid`. Case split on
   `relCarrier a n 3` in `delta7_slice_complete_exclusion` covers both
   branches; no branch missing.
2. **Count reconciliation**: branch-specific leaf checkers/forests
   (`checkLeafSemD7 false/true`, `delta7LeafOkF/T`), so the 6 cross-branch
   duplicate keys were never merged. Node-count identities proved by `rfl`:
   F = 83, T = 102, total **185** Wolfram rows (48 + 56 = 104 terminal rows;
   98 unique leaves across branches, branch labels retained).
3. **Forest**: 16 roots (mod 16) per branch; `checkMod16Forest`,
   `reusable_slice_certificate_sound_mod16`, `ValidPeriodicCol.eval_at_progression7`
   (the +5 → +7 generalization). Stage machine shifted +2 throughout
   (boundary `2n+7`, probes `7+2s` / `8+2s`, `st.2 = u (3+s)`).

## Two blockers found and fixed (development record kept)
- **Heartbeat timeout** in the first mod-16 conjunction split (2^16 case
  split). Fixed by peeling `bool_and2_eq_true` 15 times — same statement,
  no weakened conditions. (Modal cannot fix heartbeats; the limit is
  deterministic. Compile1's 450s run is kept as a development record, not
  a benchmark.)
- **Two `r = 0` leaves rejected** (F: stage 1, M 32, oddProbe — runner
  `none`; T: stage 0, M 16, gmCollision — base-depth `8 ≤ 7` false).
  Structural forest checks passed; the failure was semantic and exactly
  one leaf per branch. Root cause: at `r = 0` the probe depth
  `2r+7+s` is one step too shallow. Fixed with `checkLeafSemD7Lift`,
  which for `r = 0` only also accepts the plain checker at the lifted
  representative `r + M` (Wolfram's `nEval` lift); its soundness lemma
  discharges `q = 0` via the candidate's `2 ≤ n`. Acceptance conditions
  were not weakened. First-failing-path diagnostics are in
  `debug2.stdout.log` (every other leaf: baseOk/divOk/probe all true).

## Verification runs
| Run | Where | Exit | Elapsed | Peak RSS | stderr |
|---|---|---|---|---|---|
| compile4 | local `lake env lean` | **0** | 83 s | — | empty |
| compile5 (repeat, measured) | local | 0 (no errors, axioms printed) | 127.9 s | 2,177 MB | empty |
| lean_check | Modal (Linux, 8 CPU / 16 GB) | **0** | 44.0 s | 2,072 MB | empty |
| build_olean | Modal | 0 | 83.6 s | 2,085 MB | empty |
| quick_audit (olean import) | Modal | 0 | 480.5 s | — | empty |

Axiom audit (both machines, identical): the six Delta=7 `#print axioms`
lines list only `propext`, `Classical.choice`, `Quot.sound` (forests:
`propext` only). Logs: `compile4.*`, `compile5.*` locally;
`/Delta7PortScratch.lean.modal.*.log` in the Modal volume.

## Modal rapid-start tier (standing by, per user direction)
- Deployed app: `rule30-lean-check`
  https://modal.com/apps/wallacelebrun/main/deployed/rule30-lean-check
- Volume `rule30-lean-work`: prebuilt Linux Lean toolchain at
  `/lean-toolchain-v4.35.0` (3.3 GB), source at `/Delta7PortScratch.lean`,
  olean build at `/build/Delta7PortScratch.olean` (+ `.ilean`, source
  SHA record). Honest caveat: `quick_audit` from the olean returned the
  correct audit but took 480 s — the `#print axioms` traversal re-evaluates
  `decide` proof terms, so the olean tier helps module reuse, not audit
  latency. Full-file check on Modal (44 s) is currently the fastest loop.

## Claim boundary
- Delta=5: Lean-verified (unchanged). Delta=7: **now Lean-verified** in the
  standalone `reconLeft`/`rawWave` framework (this scratch file).
- Delta=8: untouched (separate track, per packet).
- No Problem1/Problem2 claim. Promotion to a root file
  (`Rule30Delta7SliceCertificateChecker.lean`), THEOREM_MAP update, and
  any commit/push remain pending the user's explicit call.
