# Delta=8 Lean port — result note (2026-10-28)

## Verdict

`Delta8PortScratch.lean` (this folder; §11, lines 3411–4620 appended to a
verbatim copy of `Rule30Delta7SliceCertificateChecker.lean`) compiles with
**EXIT=0** on two independent machines, and the full Wolfram Engine
certificate re-runs byte-identically. Standalone-framework exclusion only:
this does NOT prove the official kit `cell`/`Problem1` bridge (claim
boundary per HANDOFF_PACKET.md). Scratch only; no root file edited, no
commit, no push. Promotion is a separate step on the user's explicit call.

## Hashes / lines

- `Delta8PortScratch.lean` SHA-256:
  `A6AF27DEA74A197C2A8DA8E654036631A1A7BE04E21734F8057BAF7F653FB925`
  (4620 lines, 222,677 bytes; §11 = Δ=8 section)
- Input anchors re-verified: packet `83A8AC26…`, Δ7 checker `BB4A6ECA…A79014`
  (copied verbatim as `delta8_base.lean.txt`), CSV `7E59C4D0…28`.
- Wolfram rerun regenerated `delta8_bfs_rows.csv` SHA-256
  `7e59c4d0a1c4021f27a40deae36f4da09741fcebdb3862f62d9c0b47d171c228` and
  `summary.json` `d6f35c56ecc08ef784f329def4e258d4a5e211ccb337fb76f83bc1c237317895`
  — byte-identical to the packet anchors.

## Packet obligations — how each was met

1. **Init/coverage (conjecture VERIFIED, not assumed):**
   `initD8Pair b := initD7Pair b`; `initD8Pair_valid` is proved by applying
   `initD7Pair_valid`, whose hypotheses (`u 1 = true`, `u 2 = false`,
   `b = u 3`) are discharged for Δ=8 candidates by
   `Delta8CandidateSurvivesFor.relCarrier_one/two`. `initD8Full_valid`
   gives a valid stage-0 state for every candidate's own branch bit;
   `delta8_slice_complete_exclusion` case-splits on `relCarrier a n 3`,
   covering both `u3` branches.
2. **Indexing:** boundary `2*n+8`; even probe = boundary `.1` at column
   `8+2*s`, odd probe = boundary `.2` at column `9+2*s`, depth `2*n+8+s`
   (`rawWave_even_probe8`, `rawWave_odd_probe8`);
   `ValidPeriodicCol.eval_at_progression8` proved (+8). Stage advance:
   even column `8+2*s` at `dBase = 2*r+8+s`, flip to forced bit `u (4+s)`
   (`even_probe_forces_bNext8` via `sEvenFalse_valid7` at +8), odd step
   `9+2*s` → pair `(8+2*s, 9+2*s)`. **Two-step odd terminal:** the checker
   builds `stepPair (8+2*s)`, flips, `stepPair (9+2*s)`, then evaluates
   `evalPairCol1 (9+2*s)` at `dBase`, with base guards for BOTH columns
   and period-divisibility for BOTH the even intermediate and the odd pair.
3. **Counts:** generator rebuilt both branch forests from the CSV with
   branch labels retained: F (u3=0) 138 nodes / 75 leaves, T (u3=1)
   84 / 54; `delta8_forestF_node_count_eq_138`,
   `delta8_forestT_node_count_eq_84`, `delta8_forests_node_count_total`
   (= 222) all by `rfl`. Matches the packet exactly (no discrepancy).
   The three cross-branch duplicate stage-0 keys
   `(0,32,0)`, `(0,32,23)`, `(0,32,24)` (oddProbe) remain in both forests;
   branches never merged.
4. **Lift (diagnostics FIRST, per packet):** plain `checkLeafSemD8`
   accepts 126/129 leaves. `Delta8Debug.lean` (dbgLeaf8 pattern) rejects
   exactly 3 leaves, all `oddProbe`, all failing ONLY the odd base-depth
   guard `9+2*s ≤ 2*r+8+s` (runner reaches the leaf; baseE, divisibility
   hold; computed probe value already `false`):
   `(F, s=0, M=32, r=0)`, `(T, s=0, M=32, r=0)`, `(F, s=2, M=128, r=1)`.
   All have `r < 2`. `checkLeafSemD8Lift` additionally accepts the plain
   checker at `r + M` only when `decide (r < 2)`; soundness discharges
   `q = 0` via the candidate's `2 ≤ n` (works exactly for `r < 2`) and
   `q ≥ 1` by plain soundness at `r + M`. No acceptance condition weakened.
5. **Forest:** mod-32 theorem `reusable_slice_certificate_sound_mod32`
   (32 roots/branch, 31-step `bool_and2_eq_true` peel + 32-way residue
   split); generator asserts exact child counts — every `survives` row has
   exactly 1 (step1, same M), 2 (split2, 2M) or 4 (split4, 4M) children,
   residues `r, r+M, r+2M, r+3M`; assertion failures abort generation.

## Independent cross-checks (Wolfram Engine 14.2)

- **Per-leaf diag** (`diag_delta8_leaves.wls`, reuses the certificate's own
  `buildCanonicalWaves`/`Eval`): all 129 terminal leaves reproduce their CSV
  elimination at representatives `q = 0, 1, 2`; **0 mismatches**. Wolfram's
  `nEval` lift fires at `q=0` for exactly the same 3 leaves Lean rejects.
- **Full rerun** (`run_delta8_rows_verify.wls` = packet script verbatim):
  fixtures A–D all PASS; `DELTA8 closed=9 final=26,27 rows=222`;
  regenerated CSV/summary hashes identical to anchors (above).

## Runs

| run | machine | result | elapsed | peak memory |
|---|---|---|---|---|
| compile_stagea2 (theory+structural) | local Win | 0 errors | 78.4s | 442.8 MB* |
| compile_debug (per-leaf diag) | local Win | 0 errors, 126 OK / 3 FAIL classified | 93.4s | 443.0 MB* |
| compile_final1 (full, measured) | local Win | 0 errors | 79.5s | 442.8 MB* |
| compile_final2 (authoritative) | local Win | **EXIT=0** | 85s | — |
| Wolfram full rerun | local Win | **EXIT=0**, fixtures PASS | 17s | — |
| Modal `lean_check` (app rule30-lean-check) | Linux | **exit=0, ok=True** | 49.9s | 2,101.9 MB (getrusage) |

*Local peak via Start-Process polling (may under-sample; Modal's
getrusage figure is the reliable peak). Local timings were recorded
BEFORE the Modal run, per packet.

## Axiom audit (`#print axioms`, both machines identical)

- `delta8_slice_complete_exclusion`, `delta8_branch_a_complete_exclusion`,
  `initD8Full_valid`, `checkLeafSemD8_sound`, `checkLeafSemD8Lift_sound`:
  `[propext, Classical.choice, Quot.sound]`
- `delta8_forestF_sem_valid`, `delta8_forestT_sem_valid`: `[propext]`
- `ValidPeriodicCol.eval_at_progression8`,
  `reusable_slice_certificate_sound_mod32`: `[propext, Quot.sound]`
- No `sorryAx`; no `sorry`/`admit`/`native_decide`/`bv_decide`/custom
  axiom in §11 (token scan clean; only hit in file is the base file's
  line-3 header comment).

## Development record (blockers found & fixed)

1. Stage-A compile (compile_stagea, EXIT via 1 error): rewrite-pattern
   mismatch in the two-step odd-probe soundness proof —
   `unfold evalPairCol1 at hEvalFalse` unfolded the inner even-column
   evaluation inside `bNext` too, so the pattern no longer matched
   `hEval`'s LHS. Fixed by ascribing
   `hEvalFalse2 : evalPeriodicCol (9 + 2*s) _ _ _ (2*r+8+s) = false`.
   Soundness statement never changed.
2. Generator bug (pre-compile): mod-32 peel emitted a spurious `p0` step
   (33 components for 32 trees); fixed to the Δ=7 peel shape generalized.

## Files (all in this scratch folder)

`Delta8PortScratch.lean` (product), `Delta8Debug.lean` (diagnostics),
`delta8_section_template.lean.txt`, `lift_section.lean.txt`,
`delta8_generated_fragment.lean.txt`, `generate_delta8_trees.py`,
`assemble_delta8.py`, `generate_wolfram_diag.py`, `diag_delta8_leaves.wls`
(+ `.stdout.log`), `run_delta8_rows_verify.wls`, `wolfram_rerun.stdout.log`,
`compile_*.{stdout,stderr}.log`, `compile_*.meta.txt`, `measure_local.ps1`,
`analyze_delta8_rows.py`, regenerated `delta8_bfs_rows.csv`/`summary.json`.
