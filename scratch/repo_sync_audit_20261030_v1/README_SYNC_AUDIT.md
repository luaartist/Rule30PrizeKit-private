# Repo sync audit (2026-10-30)

Question: are there Lean files in the sibling Rule 30 folders that the private repo
(`Rule30PrizeKit-private`, branch `chair-ladder-2026-10-23`) does not have?

Method: read-only. `compare_lean.py` / `compare_lean_v2.py` hash every `.lean` file
(skipping `.lake`, `.git`, `build`), line endings normalized (CRLF -> LF) in v2.
Raw results: `sync_report.json` (v1, path+bytes), `sync_report_v2.json` (v2).

## Result

| Folder | .lean files | Already in private | Not in private | Verdict |
|---|---|---|---|---|
| `wolfram-rule30-challenge` | 536 | 534 (same content, flat layout vs prefixed) | 0 | Subset. The 2 differing files are OLDER, smaller versions of `Rule30DeltaSliceCertificateChecker.lean` (48,786 B vs 119,248 B in private). Nothing to import. |
| `Rule30PrizeKit` (public, `main`) | 238 | 9 identical | 69 new + 159 modified | Diverged. See below. |
| `Wolfram GCS` | 0 | - | - | No Lean files. |

## Rule30PrizeKit vs private: history has diverged

- Merge base: `cc1e0e0`. Private has 42 commits beyond it; public has 35 the private branch lacks.
- Public HEAD `0090056` is already in the private object database, so no fetch is needed.
- The 35 public-only commits (2026-10-22 .. 10-25) include:
  - conversion of `lean/` and `equivalents/` to Lean's `module` system
    (`module` / `public import` / `@[expose] public section`) - this is why 159 shared files differ;
  - `Rule30Problem3` and `ProblemThree` (Prize Problem 3);
  - white-padding / white-end / stripe-meeting / six-tail / five-tail certificates;
  - `Rule30CenterRuns`, `Rule30EtherThreeErosion`, `Rule30XorRigidity`, trace edge/merge/ambiguity;
  - 12 new `equivalents/Rule30Equivalents/*` (Szego*, PerronFrobenius, ErdosRenyi, LocalLimit, ...);
  - catalog now 118 modules.
- Dry run `git merge-tree --write-tree HEAD 0090056` : **no conflicts** (result tree `dbae5d3`).
  Nothing in the working tree was touched.

## What was copied

`import_from_Rule30PrizeKit/` holds the 69 files private lacks entirely (2.37 MB, same
relative paths). They are staged here, not in the live tree, because they use the `module`
system and depend on the 159 converted files; dropped into the old-style tree they would
not compile. The correct import is the merge (below), which brings all 69 + 159 together.

## Not done (needs an explicit go-ahead)

Merge `0090056` into the private branch (or into a new branch first), then run `lake build`.
Not committed, not pushed. Still unverified: that private-only edits still build after the
`module` conversion.

## Not covered

Non-Lean files (`Research_Papers/`, certificates, docs) and Lean files outside these
three folders (WSL comparator copies, Modal volume `rule30-lean-work`).
