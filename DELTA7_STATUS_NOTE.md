# Delta=7 checkpoint status note

Date: 2026-10-28
Base local commit: `6e88dd889f7e474f1b1954b570008af9a11671ab` on branch `chair-ladder-2026-10-23`
File: `Rule30Delta7SliceCertificateChecker.lean` (namespace `WolframRule30CertificateSoundness`)
SHA-256: `BB4A6ECAA79BE0959775314E58B44738D54664A06EC97009413875F8B8A79014`

This note records the promoted Delta=7 result, its verification evidence, and its claim boundary. The promoted root file is byte-identical to the independently checked scratch file `scratch/delta7_lean_port_handoff_20261028_v1/Delta7PortScratch.lean`.

## What is claimed

Final theorem (Section 10):

```lean
theorem delta7_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) :
    ¬ Delta7CandidateSurvivesFor a n
```

`Delta7CandidateSurvivesFor a n` requires: `2 ≤ n`; `a i = false` for every `i < n`; `a n = true`; `a (n+1) = false`; no adjacent ones anywhere (Golden-Mean); and, for every stage `s`, both `subDiag a (2*n+7) 0 s = true` and `subDiag a (2*n+7) 1 s = true`.

Proof chain: the Wolfram Δ=7 BFS closes at stage 12 (185 rows). In Lean, two branch-specific mod-16 forests (`u3 = false`: 83 nodes/48 leaves; `u3 = true`: 102 nodes/56 leaves; node counts proved by `rfl`) are checked by `checkLeafSemD7Lift false/true`; `checkLeafSemD7Lift_sound`, the mod-16 `reusable_slice_certificate_sound_mod16`, and the two-branch initialization theorem `initD7Full_valid` give `delta7_slice_complete_exclusion`, hence the theorem above. The free bit `u3` enters the initial state exactly at the even column-6 step (`stepPair 6 b` in `initD7Pair`); coverage is the case split on `relCarrier a n 3`.

## Verification status

- AGENT006 scratch runs on the identical source: local `lake env lean` EXIT=0 (83s; measured repeat 127.9s, peak RSS 2,177 MB; stderr empty), and Modal Linux `lean_check` EXIT=0 (44.0s, peak RSS 2,072 MB) plus olean build EXIT=0 (83.6s), under app `rule30-lean-check`.
- Independent AGENTX scratch re-run: EXIT=0, stderr empty.
- Promoted root-file run 2026-10-28: `lake env lean Rule30Delta7SliceCertificateChecker.lean` EXIT=0, stderr empty (logs in `scratch/delta7_promotion_20261028_v1/`).
- `#print axioms` for the Δ=7 theorems lists only `propext`, `Classical.choice`, `Quot.sound` (branch semantic forests: `propext` only). No `sorryAx`.
- Forbidden-construct scan of the new §10 section: no `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom`.
- Count reconciliation: 185 Wolfram rows = 104 terminal elimination rows, i.e. 98 unique `(stage, modulus, residue, reason)` keys. The six repeated keys occur once in each `u3` branch with the same reason; branch-specific checkers/forests keep them distinct, so no leaf is silently merged.

Development blockers found and fixed without weakening statements: a 1,600,000-heartbeat timeout in the mod-16 conjunction split (fixed by peeling `bool_and2_eq_true`), and two `r = 0` leaves accepted only via `checkLeafSemD7Lift` (Wolfram's `nEval` lift to `r + M`, with the `q = 0` case discharged by `2 ≤ n`).

## Not claimed

- This is a standalone-framework exclusion. The file has no imports and defines its own `reconLeft`/`subDiag`; it does not reference the kit's `cell` or `Problem1`. A bridge lemma (or differential validation) showing these survival predicates faithfully encode the official Rule 30 dynamics is still to do.
- Delta=8 was subsequently promoted as a standalone Lean exclusion in `Rule30Delta8SliceCertificateChecker.lean` (see `DELTA8_STATUS_NOTE.md`). All Delta>=9 and Branch C remain open in Lean.
- This is not a solution of Prize Problem 1 or Prize Problem 2. At most it is a partial result, at the same verification level as the Delta=5 checker.

## How to re-verify

From the repository root:

```sh
lake env lean Rule30Delta7SliceCertificateChecker.lean
grep -nE "sorry|native_decide|bv_decide|^axiom" Rule30Delta7SliceCertificateChecker.lean
```

Expected: exit code 0; no grep matches in §10; and the `#print axioms` output for `ValidPeriodicCol.eval_at_progression7`, `reusable_slice_certificate_sound_mod16`, `initD7Full_valid`, `checkLeafSemD7_sound`, `checkLeafSemD7Lift_sound`, `delta7_forestF_sem_valid`, `delta7_forestT_sem_valid`, `delta7_slice_complete_exclusion` and `delta7_branch_a_complete_exclusion` lists only `propext`, `Classical.choice` and `Quot.sound`.

If any result differs, treat this note as superseded and record the new result below. Before any submission, restate the result against the kit's imports and run `Check.lean` as described in `README.md`.

## Re-run log

| Date | Who or what ran it | Lean version | Source | Result | Notes |
|---|---|---|---|---|---|
| 2026-10-28 | AGENT006 (local + Modal) | 4.35.0 | SHA-256 `BB4A6ECA…A79014` | EXIT=0 | stderr empty; axioms standard only; Modal app `rule30-lean-check`; full report in `scratch/delta7_lean_port_handoff_20261028_v1/RESULT_DELTA7_LEAN_PORT_20261028.md` |
| 2026-10-28 | AGENTX independent scratch re-run | 4.35.0 | same SHA-256 | EXIT=0 | stderr empty; axioms re-checked |
| 2026-10-28 | promoted root file | 4.35.0 | same SHA-256 | EXIT=0 | stderr empty; logs in `scratch/delta7_promotion_20261028_v1/` |
