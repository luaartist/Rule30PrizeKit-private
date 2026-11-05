# Rule 30 verification roadmap (coded map)

Date: 2026-10-28
Branch: `chair-ladder-2026-10-23`
Proof anchors: Delta=5 commit `6e88dd8`; Delta=7 commit `99f4266` (local only, not pushed)
Remote at writing: `origin/chair-ladder-2026-10-23` = `98263c4`

Purpose: keep every claim attached to a map ID, an evidence artifact, and an
exit gate. Computational discovery, standalone Lean proof, independent replay,
statement/intention audit, official-dynamics bridging, and prize submission
are separate blocks. Passing one block never silently passes another.

## Map ID legend

| Prefix | Meaning |
|---|---|
| `R30-VM-*` | Verification-map blocks and gates |
| `R30-BR-*` | Mathematical bridge / remaining-proof blockers |
| `R30-SUB-*` | Official-kit submission path |
| `R30-DB-*` | Debate assets / fuel: context and candidate generation only |
| `R30-OV-*` | Overlap records: partial evidence shared by multiple lanes |
| `R30-GATE-*` | Promotion / submission decision gates |

## Current grounded status

| Object | Status | Evidence |
|---|---|---|
| Delta=5 standalone exclusion | Lean-verified, root file, locally committed | `Rule30DeltaSliceCertificateChecker.lean`, SHA-256 `B4F4E981...BE1`; `DELTA5_STATUS_NOTE.md`; re-run EXIT=0 |
| Delta=7 standalone exclusion | Lean-verified, root file, locally committed | `Rule30Delta7SliceCertificateChecker.lean`, SHA-256 `BB4A6ECA...A79014`; `DELTA7_STATUS_NOTE.md`; promoted-root EXIT=0 |
| Delta=8 standalone exclusion | Lean-verified, root file, locally promoted 2026-10-28 | `Rule30Delta8SliceCertificateChecker.lean`, SHA-256 `A6AF27DE...FB925`; `DELTA8_STATUS_NOTE.md`; promoted-root EXIT=0 |
| Delta=9, 10, 11 | Wolfram-side closure reports only | `certificates/delta5_to_11_closure_summary_wl.csv`; no Lean port yet |
| Official `cell` / `Problem1` bridge | Open | No import-level bridge from standalone `reconLeft`/`rawWave` predicates to `Ruliology.CellularAutomata.Rule30Jen.cell` / `Rule30Prize.Problem1` has been proved |
| Prize Problem 1 | Not established | No percentage-complete claim is justified |

## Verification chain

| Map ID | Block | Status | Exit condition |
|---|---|---|---|
| `R30-VM-000` | Claim-boundary registry | DONE | Status notes separate standalone theorem, Wolfram certificate, and official-problem claim |
| `R30-VM-010` | Source/toolchain hash freeze | DONE for Delta=5/7/8 | Exact source, certificate, Wolfram script, Lean toolchain, and command hashes recorded |
| `R30-VM-020` | Wolfram certificate regeneration | DONE | Regenerated rows/summaries byte-identical to anchors, or every difference explained |
| `R30-VM-030` | Lean kernel compile | DONE | `lake env lean <file>` EXIT=0 with stderr recorded |
| `R30-VM-040` | Axiom + forbidden-construct audit | DONE | Only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, `sorry`, `admit`, `native_decide`, `bv_decide`, or custom `axiom` in new sections |
| `R30-VM-050` | Kernel replay / comparator-style challenge | COMPARATOR-STYLE PASS; real comparator OPEN | Comparator-style fresh-process recheck + elaborated statement hash + axiom audit passed for Delta=5/7/8 (291-job Modal cascade). Real `comparator`/`lean4export` has not run; Modal/Linux run is the next lane |
| `R30-VM-060` | Statement / intention audit | PARTIAL | Each definition is mapped to the boundary equations it is intended to encode; reviewer signs the elaborated statement, not just its name |
| `R30-VM-070` | Coverage / count reconciliation | DONE | Rows, leaves, duplicate keys, branch labels, and node counts reconcile exactly |
| `R30-VM-080` | Boundary-case / lift soundness | DONE for standalone slices | Every rejected leaf is enumerated; every lift has a soundness proof; no guard is deleted |
| `R30-VM-090` | Cross-environment reproducibility | PARTIAL | Windows local + Modal Linux agree; clean-clone rebuild from git alone still required |
| `R30-VM-100` | Promotion hygiene | PARTIAL | Delta=7 and Delta=8 promoted (fresh root compile + status note + theorem-map update); local commits only, no push without user call |

## Mathematical blockers

| Map ID | Blocker | Status | What would unblock it |
|---|---|---|---|
| `R30-BR-110` | Remaining fixed slices Delta>=9 | OPEN | Wolfram reports closure for Delta=9, 10, 11, but no Lean ports yet. Porting every fixed slice forever is not a general Branch A theorem (MSG-093) |
| `R30-BR-120` | Universal Branch A mechanism | OPEN - likely novelty | Prefix-extension or alignment-obstruction theorem across all `n >= 2` and all tails, instead of fixed-Delta sieves |
| `R30-BR-130` | Branch C, even `k0 >= 4`, bare separator `z=2` | OPEN - likely novelty | Shifted/multi-step reduction law, or direct triangular compatibility obstruction; Theorems 147/148 do not extend as-is |
| `R30-BR-140` | Official dynamics bridge | OPEN - critical | Prove that official eventual periodicity of `center` yields a normalized Branch A/B/C candidate in the standalone survival framework (using Theorems 148/155 machinery), or give an audited differential validation against `Rule30Jen.cell` |
| `R30-SUB-150` | Official partial-result submission | BLOCKED by `R30-BR-140` | Restate verified slice results inside `Rule30Submission.lean`, then `lake build Rule30Submission`, `Check.lean --claim partial`, and comparator configs |
| `R30-SUB-160` | Full Problem 1 claim | NOT CLAIMED | Requires `R30-BR-120`, `R30-BR-130`, and `R30-BR-140` closed in the official framework |

## Parallel solver lanes (Modal cascade)

Independent lanes may run simultaneously on Modal. A lane result is only
*partial evidence* until it passes the relevant `R30-VM-*` gate. Lanes must
not wait for each other unless a listed dependency says so.

| Lane ID | Lane | Modal use | Gate before downstream use |
|---|---|---|---|
| `R30-LN-200` | Standalone Lean verification (Delta=5,7,8 frozen sources) | Parallel `lean_check` jobs | `R30-VM-030` + `R30-VM-040` |
| `R30-LN-210` | Replay / comparator-style challenges | Parallel challenge jobs per theorem | `R30-VM-050` |
| `R30-LN-220` | Wolfram certificate regeneration | Parallel BFS reruns per Delta | `R30-VM-020` + `R30-VM-070` |
| `R30-LN-230` | Delta=9/10/11 Lean ports (scratch only) | Parallel scratch compiles | `R30-VM-030` + `R30-VM-040` + count reconciliation |
| `R30-LN-240` | Candidate/training solvers (proof-attempt datasets, semantic extension, genuine-branch batches, Modal Rule30 brain) | Generate candidates only | Lean semantic checker is the only acceptance gate |
| `R30-LN-250` | Bridge scoping (official `cell`, Jen/DrivenLeft/PeriodTwo lemmas, infinity-harness obligations) | Read/search + small Lean probes | No claim until a bridge theorem compiles |
| `R30-LN-260` | External-claim audits (OpenAI-math, Anthropic 67.25%, Yang-Mills) | Source/status tracking | Debate fuel only; never a proof ingredient |

## Overlap records

Overlaps are expected and valuable. An overlap is partial evidence, not a
theorem. Every overlap record must name: participating lanes, shared
artifact/hash, what each solver actually established, the requirement still
missing, and the gate that would promote it.

| Map ID | Overlap | Partial value | Still required |
|---|---|---|---|
| `R30-OV-300` | Wolfram BFS rows <-> Lean `CertTree` forests (Delta=5,7,8) | Same rows/leaves/counts on both sides | `R30-VM-050` replay for theorem-level independence |
| `R30-OV-310` | Training/candidate solvers <-> Lean semantic checker | Candidate continuations, rejected sets, timeout sets can reveal where search stalls | Accepted Lean theorem per reused continuation; rejected/timeout records stay outside the proof |
| `R30-OV-320` | Infinity harness (729 reservoir, Ether torus, Jen preimage, persistence obligations) <-> slice exclusions | Shared language for finite witnesses vs infinite-time persistence | Explicit lift theorem connecting slice survival predicates to official dynamics |
| `R30-OV-330` | Earth-time / qutrit checkpoint artifacts <-> proof provenance | Timestamps, digests, checkpoint integrity for records | No Rule 30 dynamics claim without an explicit encoding/alignment theorem |
| `R30-OV-340` | OpenAI-math comparator pattern <-> Rule30 replay pack | Challenge-module + permitted-axiom JSON pattern to copy | Our own challenge theorems and replay runs; the 7/8 theorem itself is not an ingredient |

## Debate assets (fuel, not proof)

| Map ID | Local asset | Legitimate use | Hard boundary |
|---|---|---|---|
| `R30-DB-400` | Problem 30 training run: `springboard/modal_rule30_brain_calculator.py`, Delta=5 proof-attempt dataset, semantic-extension and genuine-branch runs, continuation-cache bridge | Test whether learned candidate generation can beat deterministic BFS; current evidence shows no accepted improvement yet | Only Lean semantic acceptance creates proof evidence |
| `R30-DB-410` | `QuantumInfinityHarness.lean` | Debate finite-witness vs continuum-persistence formulations | Packaging obligations does not discharge them |
| `R30-DB-420` | `scratch/earth_time_reference_bridge_v1` + qutrit audit | Provenance, clocks, checkpoint integrity | No map to Rule 30 dynamics has been proved |
| `R30-DB-430` | Local `openai-math` repo (`lean/docs/003.md`, `ComparatorChallenges/QuasiRiemannHypothesis.*`) | Verification-process template; external-claim audit | Quasi-RH 7/8 does not imply `Irrational centerBinary` without a new bridge theorem |
| `R30-DB-440` | Anthropic 67.25% zeros-on-line report; OpenAI Yang-Mills existence report | Timeline and motivation | Different machinery; validates neither the spiral/E6 line nor these slice proofs |
| `R30-DB-450` | Zenodo/private papers, dated git history (work from July 2025) | Priority and provenance record | Priority is not correctness; every promoted claim still needs kernel audit |

## Decision gates

| Map ID | Gate | Rule |
|---|---|---|
| `R30-GATE-500` | Scratch -> root promotion | Requires `R30-VM-030`, `R30-VM-040`, `R30-VM-070`, fresh root compile, status note, theorem-map update, local commit; user call required |
| `R30-GATE-510` | Parallel-lane merge | Overlapping partials may be combined only when their shared keys/hashes match exactly and the combined claim names every missing gate |
| `R30-GATE-520` | Official submission | Requires `R30-BR-140` plus `R30-VM-050`/`R30-VM-060` in the official kit environment; no standalone-only claim may be submitted as `Problem1` |
| `R30-GATE-530` | Novelty escalation | If a lane stalls on `R30-BR-120`, `R30-BR-130`, or `R30-BR-140` (not on compute), stop expanding search and ask the user for a new mathematical idea |

## Next executable order

1. `R30-VM-050` replay/comparator-style pack (parallel Modal lanes `R30-LN-200` + `R30-LN-210`).
2. `R30-VM-060` statement/intention audit sheets for Delta=5/7/8.
3. `R30-GATE-500` decision for Delta=8 promotion (user call).
4. `R30-BR-140` bridge scoping (`R30-LN-250`); `R30-LN-230` Delta=9-11 ports may run in parallel as partials.
5. `R30-BR-120`/`R30-BR-130` only through `R30-GATE-530` if computation alone stalls.
