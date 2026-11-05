# Delta=8 checkpoint status note

Date: 2026-10-28
Base local commit before promotion: `99f42666ef2c83f0399c3cd614bd74fc970c1d0e` on branch `chair-ladder-2026-10-23`
File: `Rule30Delta8SliceCertificateChecker.lean` (namespace `WolframRule30CertificateSoundness`)
SHA-256: `A6AF27DEA74A197C2A8DA8E654036631A1A7BE04E21734F8057BAF7F653FB925`

This note records the promoted Delta=8 result, its verification evidence, and its claim boundary. The promoted root file is byte-identical to the independently checked scratch file `scratch/delta8_lean_port_handoff_20261028_v1/Delta8PortScratch.lean`.

## What is claimed

Final theorem (Section 11):

```lean
theorem delta8_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta8CandidateSurvivesFor a n
```

`Delta8CandidateSurvivesFor a n` requires: `2 ≤ n`; `a i = false` for every `i < n`; `a n = true`; `a (n+1) = false`; no adjacent ones anywhere (Golden-Mean); and, for every stage `s`, both `subDiag a (2*n+8) 0 s = true` and `subDiag a (2*n+8) 1 s = true`.

Proof chain: the Wolfram Δ=8 BFS closes at stage 9 (222 rows). In Lean, two branch-specific mod-32 forests (`u3 = false`: 138 nodes/75 leaves; `u3 = true`: 84 nodes/54 leaves; node counts proved by `rfl`) are checked by `checkLeafSemD8Lift false/true`; `checkLeafSemD8Lift_sound`, the mod-32 `reusable_slice_certificate_sound_mod32`, and the two-branch initialization theorem `initD8Full_valid` give `delta8_slice_complete_exclusion`, hence the theorem above. Delta=8 is even, so its indexing was proved separately from Delta=7: boundary `2*n+8`, even probe column `8+2*s`, odd probe column `9+2*s`, and a two-step odd terminal check. The initial pair reuses the Delta=7 construction only after its validity proof was re-discharged for Delta=8 candidates (`initD8Pair := initD7Pair`).

## Verification status

- AGENT006 scratch runs on the identical source: local `lake env lean` EXIT=0 (authoritative run 85s; measured repeat with no errors), Modal Linux `lean_check` EXIT=0 (49.9s, peak RSS about 2,102 MB), under app `rule30-lean-check`; Wolfram Engine rerun EXIT=0 with regenerated CSV/summary byte-identical to the packet anchors. Full report: `scratch/delta8_lean_port_handoff_20261028_v1/RESULT_DELTA8_LEAN_PORT_20261028.md`.
- Independent AGENTX scratch re-run: EXIT=0, stderr empty.
- Promoted root-file run 2026-10-28: `lake env lean Rule30Delta8SliceCertificateChecker.lean` EXIT=0, stderr empty (logs in `scratch/delta8_promotion_20261028_v1/`).
- `#print axioms` for the Δ=8 theorems lists only `propext`, `Classical.choice`, `Quot.sound` (branch semantic forests: `propext` only). No `sorryAx`.
- Forbidden-construct scan of the new §11 section: no `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom`.
- Count reconciliation: 222 Wolfram rows = 129 branch-qualified terminal rows, i.e. 126 unique `(stage, modulus, residue, reason)` keys. The three repeated stage-0 keys occur once in each `u3` branch with the same reason; branch-specific checkers/forests keep them distinct.

Development blockers found and fixed without weakening statements: a rewrite-pattern mismatch in the two-step odd-probe soundness proof, one generator peel bug, and exactly three odd-probe leaves accepted only via `checkLeafSemD8Lift` (Wolfram's `nEval` representative lift to `r + M` for `r < 2`, with the `q = 0` case discharged by `2 ≤ n`).

## Not claimed

- This is a standalone-framework exclusion. The file defines its own `reconLeft`/`subDiag` machinery; it does not establish the official `Problem1` statement. A bridge lemma (or audited differential validation) showing these survival predicates faithfully encode the official Rule 30 dynamics is still to do.
- Delta>=9 and Branch C remain open in Lean. Wolfram-side closure reports for Delta=9, 10, 11 are outlines only, not Lean ports.
- This is not a solution of Prize Problem 1 or Prize Problem 2. At most it is a partial result, at the same verification level as the Delta=5 and Delta=7 checkers.

## How to re-verify

From the repository root:

```sh
lake env lean Rule30Delta8SliceCertificateChecker.lean
grep -nE "sorry|native_decide|bv_decide|^axiom" Rule30Delta8SliceCertificateChecker.lean
```

Expected: exit code 0; no grep matches in §11; and the `#print axioms` output for `ValidPeriodicCol.eval_at_progression8`, `reusable_slice_certificate_sound_mod32`, `initD8Full_valid`, `checkLeafSemD8_sound`, `checkLeafSemD8Lift_sound`, `delta8_forestF_sem_valid`, `delta8_forestT_sem_valid`, `delta8_slice_complete_exclusion` and `delta8_branch_a_complete_exclusion` lists only `propext`, `Classical.choice` and `Quot.sound`.

If any result differs, treat this note as superseded and record the new result below. Before any submission, restate the result against the kit's imports and run `Check.lean` as described in `README.md`.

## Re-run log

| Date | Who or what ran it | Lean version | Source | Result | Notes |
|---|---|---|---|---|---|
| 2026-10-28 | AGENT006 (local + Modal) | 4.35.0 | SHA-256 `A6AF27DE…FB925` | EXIT=0 | stderr empty; axioms standard only; Modal app `rule30-lean-check`; Wolfram rerun byte-identical |
| 2026-10-28 | AGENTX independent scratch re-run | 4.35.0 | same SHA-256 | EXIT=0 | stderr empty; axioms re-checked |
| 2026-10-28 | promoted root file | 4.35.0 | same SHA-256 | EXIT=0 | stderr empty; logs in `scratch/delta8_promotion_20261028_v1/` |
