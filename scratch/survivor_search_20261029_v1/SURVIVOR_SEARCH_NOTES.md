# Survivor search (inverse approach) - notes so it is not lost

Date: 2026-10-29. Status: scratch/exploration. Nothing here is a proof.
Files: `survivor_sat.py` (encoder + solver), `sweep.py` (driver).

## Idea (user's)
Instead of proving Delta = 9, 10, 11 die, try to CONSTRUCT a long-lived
Branch-A carrier with SAT. Either it finds an unexpected long-lived
corridor (exposes the algebraic structure keeping a branch alive), or
UNSAT cores / minimal conflicts across Delta show a common invariant,
which is the only route to a single Lean proof for R30-BR-120 ([B]).

## What was built
`survivor_sat.py` encodes EXACTLY the Lean predicate
(`Rule30DeltaSliceCertificateChecker.lean`, `subDiag a M j s = reconLeft a (M+s) (s+j)`):
- carrier `a`; first-one index n >= 2; `a_i = false` for i < n; `a_n = true`;
  `a_{n+1} = false`; Golden-Mean (no `11`);
- for stages s = 0..S-1 and j in {0,1}: `reconLeft a (2n+Delta+s) (s+j) = true`.
- `reconLeft` gates are Tseitin-encoded: `x = p xor (q or r)`.
- Proved lead-zero region (`d>=1, d+r <= 2n+1 -> d odd`) is used as constants,
  so cost is linear in n (strip of width ~2S+Delta).
- Solver: CaDiCaL 1.5.3 through python-sat.
SAT = a depth-S prefix of a possible survivor exists for that (Delta, n, S).
UNSAT = no carrier survives S stages. Finite S only.

Validation: self-test builds SAT models and re-checks them against a direct
transcription of `reconLeft` (0 violations, 7 cases). Earlier test:
`reconLeft` matches the Rule 30 update rule (0 violations / 200 carriers).

## First results (n = 2..24, S <= 40)
| Delta | deepest surviving stage | Wolfram closure stage (all n) |
|---|---|---|
| 5 | 9 (n=7) | 13 |
| 6 | 2 | 2 (Thm 157 agrees exactly) |
| 7 | 4 | 12 |
| 8 | 4 | 9 |
| 9 | 7 (n=6) | 11 |
| 10 | 3 | 8 |
| 11 | 3 | 13 |
All <= the all-n closure stage, as it must be. Delta=6 matching exactly is
the strongest consistency check. (Larger-n sweep n<=600 was running at the
time of writing; results go in `sweep_*.json` when done.)

## Correction to an earlier remark of mine
"Delta5 survivors at n = 7, 135, 198 ..." came from the theorem map
(mod-512 Stage-6 survivors: 7, 135, 198, 263, 391, 450, 454), NOT from my
sweep. My sweep so far only confirms n = 7 reaches stage 9 for Delta=5.

## Why 7 and 135 (user's observation, verified)
135 - 7 = 128 = 2^7. 263 - 135 = 128, 391 - 263 = 128: the classes
7,135,263,391 are one progression with step 2^7 mod 512. Certificate nodes
are 2-adic residues (stage s, modulus M = 2^k, residue r). A class that is
not killed at modulus 2^k splits into r and r + 2^k mod 2^(k+1), e.g.
`.split2 7 1024 962 (.leaf 8 2048 962 .gmCollision) (.leaf 8 2048 1986 .gmCollision)`
with 962 + 1024 = 1986. So deep survivors cluster in 2-adic towers; a flat
loop over n is an inefficient way to explore them.
Delta5 tree: closure at stage 13; deepest leaves at modulus 16384 = 2^14
(`DELTA5_STATUS_NOTE.md`: residues 1031, 9223).

## Evidence for the "feature vector" claim (verified in
`delta5_invariant_discovery_v1/SUMMARY_RESULTS.md`)
Finite 116-node Delta5 corpus: `stage + r mod 2^13` and
`stage + prefix_suffix_7` first reach 0 action conflicts
("not_falsified_on_116_nodes"; 115 and 89 distinct keys).
CAVEATS (important):
- 89-115 keys over 116 nodes is close to memorizing the table. No collision
  there does not mean the feature generalizes.
- Only Delta=5 was tested; nothing across Delta yet.
- Falsification is one-sided: "not falsified" is not "predictive".

## Mutagen / training history (verified in `delta5_method_research_v1`)
- Original `quantum_evolution_forest.py` is NOT in the archive; only driver,
  logs, exported EEG forests (126-129 channel inputs) and transcripts.
- Our certificate state is a ~16-feature vector; the old forests cannot be
  reused; new policies must be trained from scratch.
- 20-candidate branch batch: 15 checker_rejected, 5 timeouts, 0 accepted.
  Cause per that note: immediate-leaf replacements ignored needed
  continuations; the useful mutation is "continuation-preserving subtree
  mutation" (mutate one deeper child, keep verified sibling, require full
  `checkCertTree checkLeafSem` pass, compare size only after acceptance).

## Plan (steering): 2-adic tree search driven by SAT, trained policy second
1. Node = (Delta, s, M = 2^k, r). Do NOT sweep flat n.
2. For each node test several representatives n = r + j*M (j = 0..J).
   Soundness note: SAT/UNSAT on a few representatives does NOT decide the
   whole class. It only proposes: all-UNSAT -> propose `.leaf s M r .gmCollision`;
   all alive with same survival -> propose `.step1`; diverging survival or
   conflict depending on bit k -> propose `.split2`.
   ONLY the Lean `checkCertTree checkLeafSem` call accepts a proposal.
3. At each surviving node extract the SAT backbone: which first 7 carrier
   bits are forced (true in all models / false in all models). Build features
   (Delta, s, k, r, forced_7bit_suffix).
4. Train an ExtraTrees / decision tree on solved nodes (action label);
   hold out whole residue subtrees (e.g. roots 6, 7 as before) to test
   generalization. A rule set that predicts held-out nodes and works across
   Delta 5..11 would be the first real candidate invariant for [B].
5. Store only checker-accepted subtrees in `proof_continuation_cache_bridge_v1`.
6. Run on Modal (parallel over nodes), S = 50/100/200 and Delta 5..60.

## Honest expectations
- UNSAT at small S for every Delta is the likely outcome (closure stages are
  8-13). A corridor surviving to S=50+ at any Delta would be a big surprise
  and the first thing to double-check against the Lean predicate.
- Whatever invariant a model finds must be turned into a Lean theorem about
  ALL n and ALL Delta. A fitted classifier is a hint, not a proof.
- This is still the period-2 frame (see MAP_TO_PROBLEM1.md scope correction).

## Modal sweep results so far (n = 2..4096, S<=24, SAT oracle) - 2026-10-29
| Delta | max surviving stage | n at max | Wolfram closure stage | match |
|---|---|---|---|---|
| 5 | 13 | 1031 (unique) | 13 (deepest leaf residue 1031) | exact |
| 6 | 2 | 640 values of n | 2 (Thm 157) | exact |
| 7 | 11 | 3626 | 12 | 1 short; deeper n beyond 4096 likely |
| 8 | 9 | 944, 948, 1968, 1972 | 9 | exact |
| 9 | 11 | 1030, 3557 | 11 | exact |
| 10 | 8 | 111, 1647, 2159 (2688/4095 n done) | 8 | exact so far |
| 11 | 8 (only 256 n done) | 208 | 13 | incomplete |
Reading: independent corroboration of the Wolfram closure stages (including
Delta 9 and 10, which have no Lean proof). No corridor survives past the
closure stage; survivor counts per stage decay steadily (Delta5: 1024, 1791,
640, -, 416, 128, 40, 36, 12, 5, -, 2, -, 1 at stages 0..13). Value of more
Delta < 11 is now exhausted; new information only for Delta >= 12 and larger n.
Raw per-chunk JSON: scratch/survivor_search_20261029_v1/vol_s24/
