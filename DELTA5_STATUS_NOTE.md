# Delta=5 checkpoint status note

Date: 2026-10-27
Checkpoint: commit `235eae09e69a5fd946e9a549895562f25606e006` on branch `chair-ladder-2026-10-23`
File: `Rule30DeltaSliceCertificateChecker.lean` (namespace `WolframRule30CertificateSoundness`)

This note records what the checkpoint claims, what was and was not verified, documentation errors found on review, and how to re-verify. No proof code was changed in the commit that adds this note.

## What the checkpoint claims

Final theorem, as written in Section 9:

```lean
theorem delta5_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta5CandidateSurvivesFor a n
```

`Delta5CandidateSurvivesFor a n` requires all of: `2 ≤ n`; `a i = false` for every `i < n`; `a n = true`; `a (n+1) = false`; no adjacent ones anywhere (Golden-Mean); and, for every stage `s`, both `subDiag a (2*n+5) 0 s = true` and `subDiag a (2*n+5) 1 s = true`.

The theorem says no carrier `a` and index `n` satisfy all of these. Proof chain: `reusable_slice_certificate_sound` (Section 5) applied to `delta5_forest_sem_valid` (a `decide` check of eight certificate trees `delta5Tree0 .. delta5Tree7` rooted at residues 0..7 mod 8) and `checkLeafSem_sound` (Section 9, built on `advanceStageStatePair_sound`, `checkTerminalStageStatePair_sound`, `evalPeriodicCol_eq_rawWave` and `reconLeft_eq_rawWave`). The deepest leaves are at stage 13, modulus 16384 (residues 1031 and 9223).

## Verification status

- The commit message reports Lean 4.35.0 with EXIT=0, from the committer's local run (assisted by an AI coding agent). This was not independently re-run when this note was written.
- **Independent re-run completed 2026-10-28 (this working session):** `lake env lean Rule30DeltaSliceCertificateChecker.lean` exited `0` with empty stderr on the current working-tree file (SHA-256 `B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1`, i.e. checkpoint `98263c4` plus the one-line 59-leaf docstring correction below). The `#print axioms` output lists only `propext`, `Classical.choice` and `Quot.sound`; a tool scan for `sorry|native_decide|bv_decide|^axiom` matched only the header docstring line stating that none are used. Wolfram Engine 14.2.0 also re-ran `scripts/VerifyDelta5AndSlicesCertificate.wls`: all regression fixtures passed, Delta=5 closed at stage 13 with 116 rows exported, Fixture E passed, and the Delta=5..11 two-depth state-return table reproduced (Delta=5 s=13, 6 s=2, 7 s=12, 8 s=9, 9 s=11, 10 s=8, 11 s=13). Certificate CSV hashes were unchanged by the re-run. Logs are preserved in `scratch/delta5_reverification_20261028_v1/`.
- A read-through of the committed Section 5-9 source was done on GitHub. In the added lines no `sorry`, `native_decide` or `axiom` declaration was seen. This was a manual read, not a tool scan.
- The structure agrees with the earlier survivor lists in `THEOREM_MAP_1_TO_173.md` (residues 7, 135, 198, 263, 391, 450, 454 mod 512; 1031 mod 2048; 1222 mod 4096): each is closed by a leaf in the trees.

## Corrections found on review (documentation only)

1. The docstring on `delta5_forest_sem_valid` says "all 68 terminal leaves". The trees contain 59 leaves (1+8+10+2+1+8+15+14 for trees 0..7 by hand count), which matches the Section 6 docstring ("59 terminal leaves") and the 116-node count proved by `delta5_forest_node_count_eq_116`. **Applied locally 2026-10-28:** "68" replaced with "59" in that docstring and the file recompiled with EXIT=0 (see re-run log).
2. The commit message says "Section 7". The work spans Sections 7-9: Section 7 (survival predicate, coordinate identity, even-column forcing), Section 8 (periodic-column evaluator and its correctness), Section 9 (stage-step soundness, leaf soundness, exclusion theorems).
3. `THEOREM_MAP_1_TO_173.md` still lists Delta=5 as having surviving residue families. Within this framework those are superseded by `delta5_branch_a_complete_exclusion`; the map was reconciled on 2026-10-28 after the independent re-run (the Delta=5 sieve history is retained, marked superseded by the standalone checker, with the official-`cell` bridge caveat kept explicit).
4. `scratch/delta5_branching_smoke_r2_s7_v1/LeanSource/` and `scratch/delta5_genuine_branch_batch_run_v1/LeanSource/` contain older 2546-line copies of the checker. They are not the checkpoint file and must not be used for verification.

## Not claimed

- Only the Delta=5 slice of Branch A is excluded. Delta=7, Delta=8, all Delta>=9, and Branch C remain open per `THEOREM_MAP_1_TO_173.md`.
- The module has no imports and defines its own `reconLeft` and `subDiag`. It does not reference the kit's `cell` or `Problem1`. That `Delta5CandidateSurvivesFor` faithfully encodes the Rule 30 boundary equations rests on earlier theorems that were not audited here. A bridge lemma, or a differential test against the kit's `cell`, is still to do.
- This is not a solution of Prize Problem 1 or Prize Problem 2. At most it is a partial result.

## How to re-verify

From the repository root, on commit `235eae0` or any later commit that changes the file:

```sh
lake env lean Rule30DeltaSliceCertificateChecker.lean
grep -nE "sorry|native_decide|bv_decide|^axiom" Rule30DeltaSliceCertificateChecker.lean
```

Expected: exit code 0; no grep matches; and the `#print axioms` output for `reconLeft_eq_rawWave`, `rawWave_prefix_locality`, `rawWave_even_col_top_bit_xor`, `test_diff_prefix10_depth2`, `test_diff_prefix10_full_grid`, `evalPeriodicCol_eq_rawWave`, `test_stage13_ptree_speed`, `stage13_rawWave_2080_and_periodic`, `checkLeafSem_sound`, `delta5_forest_sem_valid`, `delta5_slice_complete_exclusion` and `delta5_branch_a_complete_exclusion` lists only `propext`, `Classical.choice` and `Quot.sound`.

If any result differs, treat this note as superseded and record the new result in the log below. Before any submission to the Rule 30 Prize kit, restate the result against the kit's imports and run `Check.lean` as described in `README.md`.

## Re-run log

| Date | Who or what ran it | Lean version | Commit | Result | Notes |
|---|---|---|---|---|---|
| 2026-10-27 | committer's local run (reported, not independently seen) | 4.35.0 | `235eae0` | EXIT=0 (reported) | |
| 2026-10-28 | this working session (independent local re-run) | 4.35.0 | `98263c4` + local 59-leaf docstring fix | EXIT=0 | stderr empty; `#print axioms` only `propext`, `Classical.choice`, `Quot.sound`; forbidden-construct scan matched only the header docstring; Wolfram 14.2.0 re-run passed all fixtures and the Delta=5..11 closure table; certificate CSV hashes unchanged. Logs in `scratch/delta5_reverification_20261028_v1/`; checker SHA-256 `B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1`. |
| | | | | | |
