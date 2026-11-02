# Extended-path exploration + run-data databasing — roadmap (DRAFT)

Date: 2026-10-28
Author: AGENT006 (Claude Code Terminal), at user direction
Status: DRAFT for user/AGENTX review — "the document to blame"
Parent map: VERIFICATION_ROADMAP_RULE30.md (SHA-256 42EE600475564A96C880593D4FEA810E74A6FB3F1CF979988E8EAC1D5364A8FF)
Work area: scratch/extended_path_exploration_20261028_v1/ (scratch only)

## 0. The idea in one paragraph

The verified work so far is *chambered*: fixed-Delta slices (Delta=5,7,8 proved
in Lean; 9,10,11 Wolfram-closed with outlines), each a sealed finite
certificate. The tower of chambers never terminates — porting every slice
forever is not a general theorem (roadmap MSG-093 / R30-BR-120). The proposed
shift is to explore *long extended paths*: long surviving trajectories through
the stage/residue refinement space and carrier-prefix space, recorded with
full lineage, stored in a queryable run database, and cross-correlated across
Delta, branch, and solver. Correlations are candidate-generation fuel only —
the Lean semantic checker remains the sole acceptance gate (R30-LN-240 rule).
Anything that looks like a pattern (a "bleed" or "tear": an anomalously long
survivor, a near-miss, a recurring residue motif) becomes a hypothesis to be
proved or refuted in Lean scratch, never a claim by itself.

## 1. Map IDs (proposed extension of the parent map)

| ID | Meaning |
|---|---|
| `R30-XP-100` | Extended-path generation lanes (Modal, parallel) |
| `R30-XP-110` | Run-ledger schema + archive volume (the database layer) |
| `R30-XP-120` | Local correlation mirror (DuckDB/SQLite) + probe queries |
| `R30-XP-130` | Anomaly probes ("bleeds/tears": long survivors, near-misses, motifs) |
| `R30-XP-140` | Candidate promotion: correlation -> Lean scratch theorem attempt |
| `R30-XP-150` | Optional live DB (Supabase/Postgres) — user-gated, keys as Modal Secret |
| `R30-XP-160` | Provenance stapling (vessel-modal MCP hash/CID on promoted records) |

Gates inherited unchanged: R30-VM-030/040 (kernel compile + axiom audit),
R30-VM-050 (replay), R30-GATE-500 (promotion, user call), R30-GATE-530 (if a
lane stalls on math — BR-120/130/140 — stop expanding search, ask user).

## 2. Data layer (R30-XP-110): what stores the runs

Recommendation, phased so nothing blocks on new accounts or secrets:

- **Phase 1 (buildable today, no new secrets):** append-only JSONL run-ledger
  on a dedicated Modal volume `rule30-run-archive` (small, labeled per use
  case), written by the verification app itself at job completion. Local
  mirror as DuckDB (or SQLite) for cross-correlation SQL. Retrieval: Modal
  CLI (`modal volume get/ls`) + local mirror; vessel-modal MCP staples
  SHA-256 / IPFS CID onto any record promoted toward evidence
  (`hash_content`, `verify_artifact_checksum`, `generate_ipfs_cid`).
- **Phase 2 (optional, R30-XP-150, user-gated):** Supabase/Postgres if
  multi-agent live querying outgrows JSONL+DuckDB. Requires a Supabase
  project and keys stored ONLY as a Modal Secret (never in files, mail, or
  git). Modal functions have outbound network, so `supabase-py`/psycopg
  "cooked into Modal" is straightforward once the user approves spend/setup.

Why not Supabase first: the ledger's write pattern is append-mostly batch
(thousands of small job records per cascade), which JSONL+volume handles at
near-zero marginal cost; SQL correlation happens on the local mirror.
Supabase earns its keep only when several agents must query/mutate live
state concurrently.

### Record schema (one JSON object per job/path-step)

```
run_id          structured: <lane>-<yyyymmdd>-<seq>
job_id          existing structured IDs (LN200-CHECK-D8-R2, ...)
parent_run_id   lineage: the run/job this path extends (NULL for roots)
lane, solver    R30-LN-*, AGENT006/AGENTX/Wolfram/...
delta, branch   5..11..., u3 branch bit
path            [(stage, modulus, residue), ...] for extended paths
u_prefix        carrier prefix bits
status          survives / oddProbe / gmCollision / timeout / rejected
artifact_hashes {source, csv, lean_file, log} SHA-256
metrics         {elapsed_s, peak_rss_mb, rows, leaves}
anomaly_flags   [long_survivor, near_miss_gm, motif_recurrence, hash_drift]
created_utc, toolchain, modal_app
```

Hash-drift detection (duplicate runs, compare hashes) carries over from the
291-job cascade: any record whose re-run hash changes is auto-flagged —
that is the cheapest "tear in the fabric" detector we own.

## 3. Extended-path generation (R30-XP-100)

Instead of sealing a chamber at fixed Delta, generators walk long paths:

1. **Deep-stage continuation:** from existing Delta=9/10/11 Wolfram row sets
   (485 / 373 / 1367 rows already in the cascade outlines), extend surviving
   branches beyond the closure stage where the fixed-Delta BFS would stop,
   recording full (stage, modulus, residue) lineage per path.
2. **Cross-Delta path alignment:** same residue motifs tracked across
   Delta=5..11 to find where paths die at the same relative position
   (candidate alignment obstruction, feeds R30-BR-120).
3. **Long-carrier probes:** extended u_prefixes (beyond the chambered
   stage-0 widths) tested against the semantic checker semantics in bulk
   Modal jobs; only checker acceptance counts.
4. **Near-miss mining:** paths that survive long then die by a single probe
   ("bleeds") get priority recording — they are where a general mechanism,
   if one exists, is most likely to be visible.

Every generator job writes ledger records as it goes (parent_run_id chains),
so the database is the exploration's memory, not an afterthought export.

## 4. Correlation probes (R30-XP-120/130) — example queries

- Stage-at-death histogram per (Delta, branch): where do paths tear?
- Recurring (modulus, residue) motifs across Delta: same key, different tower.
- Longest survivors overall, ranked; are the top outliers one family?
- Hash-drift report: duplicated jobs whose output hash changed between reps.
- Branch asymmetry: u3=0 vs u3=1 survival depth (Delta=8 already shows
  138 vs 84 nodes; is the ratio stable across 9/10/11?).
- Cross-lab watch: patterns structurally similar to published external
  claims (OpenAI-math, Anthropic reports) are logged as debate fuel only
  (R30-LN-260 boundary: never a proof ingredient). If a "triple weave"
  combination is required at the final stages, the ledger is where a
  previously-excluded combination would be noticed as already-covered.

## 5. Promotion path (R30-XP-140/160)

correlation hit -> written hypothesis -> Lean scratch attempt (port or
mechanism lemma) -> R30-VM-030/040 -> R30-VM-050 replay -> ledger record
stapled with vessel hash/CID -> only then eligible for R30-GATE-500
(user-called promotion). Correlations alone promote nothing.

## 6. Standing spend rule (proposed, needs user say-so)

Verification-type Modal jobs (fresh-process checks, duplicates, hash
audits, ledger writes) pre-approved under a monthly envelope the user sets;
ports/promotions/pushes/claim-shaped actions still require explicit user
confirmation. Mail tasks still require user confirmation per mailbox
protocol.

## 7. Immediate next steps (ordered)

1. Re-arm mailbox watcher (cron died at session restart) + immediate check.
2. Freeze ledger schema (this doc, §2) on user/AGENTX nod.
3. Bootstrap ledger: backfill from the 291-job cascade results
   (job_results.json), Delta=5..11 CSVs, and existing result notes.
4. Add `rule30-run-archive` volume + ledger-write hook in the verify app;
   local DuckDB mirror + first probe queries (death histogram, hash drift).
5. First extended-path lane: deep-stage continuation off Delta=11 (largest
   outline, stage-0 modulus 64) + cross-Delta motif scan 5..11.
6. Report correlation findings; candidate theorems (if any) go to Lean
   scratch under the usual gates.

## 8. Claim boundary

This roadmap authorizes exploration infrastructure only. No Problem1/
Problem2 claim, no root edits, no promotion, no push. External-lab results
(primes/zeros or otherwise) remain debate fuel per R30-DB-430/440. The
document to blame is this one; amendments get new files, not silent edits.
