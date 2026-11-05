# Mutagen -> Rule 30 PORT (side project, scratch only)

Date: 2026-10-30. Status: INVENTORY + CONTRACT DRAFT. Nothing ported yet. No pickle loaded.
Not on the Problem 1 proof path. Branch C predicate/time-origin review comes first
(see `../branch_c_lean_20261030_v1/README_BRANCH_C.md`).

## 1. What the original Mutagen pipeline actually is (read from code, 2026-10-30)

Source read: `D:\00_MUTAGEN_GANK_CHALLENGE_1\00_MUTAGEN_GANK_CHALLENGE_1\train_mutagen_real_hbn.py`
and the first lines of `evolved_challenge1_forest_50forests.py`; plus
`vessel-production/.../iter_006/random_forest_mutagen.py` (a different, later object).

| Piece | Fact |
|---|---|
| Learner | scikit-learn RandomForest (regression of response time) wrapped by `QuantumEvolutionForest` imported from `../00_MUTAGEN_GANK/quantum_evolution_forest.py` |
| That module | NOT in the challenge folder. Search of D:, E: in progress (see section 5). Without it the stages below are described only by their call names. |
| Stages (call order in `main()`) | 1 mass generation (`n_forests`, `trees_per_forest=5`) -> 2 coherence flood (top 30%) -> 3 error-correction rerank on validation (top 50%) -> 4 mutation flood (top 60%) -> 5 final coherence study (`n_final`) |
| "22 elite trees" | `n_final = min(22, len(trees))` is a HARD-CODED constant in this script ("22 elite trees for Challenge 1"). It is a submission choice, not a derived quantity. |
| Export | `export_evolved_forest` writes PURE PYTHON `if x[i] <= threshold: ... return float` per tree (NO PICKLE). Header per tree: Blake hash, coherence, generation, mutations, survival stages. |
| Inputs | EEG samples, 129 channels (float amplitudes ~1e-4), label = real response time (seconds) |
| Tree meaning | Regression tree: splits are float thresholds on EEG channels, leaves are float RT predictions. NOT a proof object. |
| Parallelism | `n_cores=24` CPU forests (the sklearn path). A "GPU" path is not visible in these files. |

Consequence: a saved Mutagen artifact carries (a) float thresholds on 129 features, (b) float leaves, (c) a Blake hash,
(d) bookkeeping (coherence, generation, mutations, stages). Nothing in it carries a Boolean or residue-class meaning.
Printing an old tree shows EEG rules; it cannot show Rule 30 content.

Separate object: `iter_006/random_forest_mutagen.py` is `RandomForestRegressor(n_estimators=10, warm_start=True, max_depth=5)`
over 5 summary statistics of a ternary tensor -> routing bias. Different purpose (BitNet/TPH routing). Not the elite-forest method.

## 2. Three tree objects that must stay distinct (user-accepted framing)

| Object | Nodes/branches mean | Leaf meaning |
|---|---|---|
| Mutagen saved tree | float threshold on a feature | float prediction |
| Lean `PTree` (periodic-wave evaluator) | Boolean sequence structure | evaluator value |
| Lean `CertTree` (`checkCertTree_sound`) | residue-class case split `M, r` (`split2`/`split4`) | `TerminalReason` (`oddProbe` / `gmCollision`) backed by `leafOk` |

## 3. Port contract (must be filled before any coding)

Choose ONE role first. Candidates:

| Role | Node | Branch | Carried state | Leaf justification | Coverage argument |
|---|---|---|---|---|---|
| R1 carrier-bit tree for a FIXED (M,k0) | one carrier bit a_i | a_i = 0 / 1 | prefix bits + Golden-Mean | probe `reconLeft b (M+s) s*` evaluates false (cone-local) | all GM completions under cone bound (done by `decide +kernel` for M=19,k0=4) |
| R2 parameter tree for fixed k0 | residue class of M mod 2^j | split2/split4 | (M mod 2^j, stage) | terminal probe failure / GM collision, same `leafOk` | `checkMod8Forest`-style: all residues covered |
| R3 search controller | which residue/stage to expand next | learned ranking | - | none (proposals only) | proposals are verified independently |

Recommended first role: R3 over R2 (learning proposes splits, exact code + Lean verify). R1 is already solved without learning for the single pair.

Six contract questions per role (must be answered in writing before the port):
1. What does a node represent? 2. What does a branch condition mean? 3. What state passes to children?
4. What justifies a terminal leaf? 5. How is complete coverage established? 6. What exact object does the exporter write?

## 4. First acceptance test (bounded, exact)

Target: (M=19, k0=4), stages 0..9. Known exact answer (Lean): survivors exist through stage 8, none survive stage 9
(`../branch_c_lean_20261030_v1/BranchC_m19_k4_Exclusion.lean`, axioms propext/Quot.sound).
Port is accepted only if its exported structure is checked by the existing exact recurrence AND matches this Lean theorem
(or an equivalent CertTree is accepted by `checkCertTree_sound` machinery).
Hold out cases from any training: e.g. train on a set of (M,k0); test on unseen (M,k0), compare:
time/cost to an accepted certificate, certificate size, number of invalid proposals, verification time.

## 5. Open items (do in order)
1. Locate `quantum_evolution_forest.py` (search running) - needed to know what stages 2-5 literally compute ("coherence", "mutation").
2. `D:\000_EEG_CLI` path review: it contains `DATA_PATH_CONFIG.py`, `update_paths.py`, `original_paths/`, TPH scripts, sizeable
   `.pth` (18 MB), `*.sha256(.ots)` timestamps. If anything is reused, paths there need review first. Not touched.
3. Decide role (R1/R2/R3) and write the six-point contract.
4. Features for any learner must be exact Rule 30 quantities (stage, residues, cone bits), not EEG-style floats.
5. Isolation: never `pickle.load` an unfamiliar PKL; the original export is pure Python specifically to avoid this.

## 6. Claims NOT made
- EEG-trained trees encode Rule 30: no evidence.
- Hard-coded 22 is meaningful for Rule 30: it is a Challenge-1 submission constant.
- A port will beat existing exact search: untested. Existing exact search is already fast for the bounded case.
