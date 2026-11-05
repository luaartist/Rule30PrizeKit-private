# Method Research: Mutagen, TPH, and Certificate Candidate Generation

**Status:** research only. No checker test, training run, holdout access, proof edit, or artifact mutation was performed.

## Evidence reviewed

### Current certificate mechanics

- `CertTree` supports `leaf`, `step1`, `split2`, and `split4`.
- `checkCertTree` checks the expected modulus/residue flow through a proposed tree.
- `checkLeafSem` runs the stage-state construction and checks an `oddProbe` or `gmCollision` terminal condition.
- `checkLeafSem_sound` supplies the semantic bridge; `delta5_forest_sem_valid` verifies the encoded forest with `checkLeafSem`.
- The completed 20-candidate direct-split batch tried only immediate two-leaf continuations. It obtained 15 exact false checker theorems and 5 bounded timeouts. It therefore does not rule out larger or continuation-preserving split trees.
- The successful paired comparison at `(s=7,M=1024,r=962)` established a semantically accepted `split2` alternative with both stage-8 `gmCollision` leaves. Its cost is 3 nodes/2 leaves, compared with the canonical `step1` cost of 2 nodes/1 leaf; it is valid but not smaller.

### Historical Mutagen evidence

`train_mutagen_real_hbn.py` invokes an external `QuantumEvolutionForest` driver with five recorded phases: mass generation, coherence filtering, validation reranking, mutation, and final selection. The archived local directory does not include the executable `quantum_evolution_forest.py` implementation. It contains the driver, logs, exported trees, and conversation transcripts.

The logs document survivor pruning and validation reranking. The transcript describes hyperparameter variation and subtree-oriented mutation language, but it is not executable source evidence. The useful transferable principle is therefore limited to this: **generate structured variants, validate them independently, and select only after validation.**

The exported 22-tree models are fixed depth-3 EEG regressors whose `predict` function returns the arithmetic mean of tree scalar outputs. Their trees index channels through 126 or 127. They cannot be used directly on certificate state features.

### TPH and Wolfram evidence

The TPH organizer maps or links models into a `3 × 729` arrangement. It does not implement a certificate candidate generator, semantic checker, or routing learner. The preserved training transcript explicitly states that the RandomForest training driver does not import TPH. TPH is contextual history, not a verified operational component of the Mutagen training path.

The Wolfram phase-two design is post-prediction bias correction for EEG regression. It is not analogous to certificate closure: certificate candidates require exact boolean feasibility and proof evidence, not scalar regression correction.

## Research conclusion

The direct-split batch failed because it replaced both children of a canonical branch with immediate leaves. In the encoded certificate, some children need deeper `split2` or `step1` continuations before a terminal condition can close. The generic reason-pair grid does not preserve that state-transition structure.

The historically justified transfer is **not** TPH routing, EEG feature reuse, or coherence score reuse. It is a constrained mutation workflow:

1. preserve a semantically verified sibling subtree;
2. mutate exactly one descendant subtree at a compatible expected `(M,r)` coordinate;
3. require the complete candidate root to pass `checkCertTree checkLeafSem`;
4. compare certificate size only after semantic acceptance.

Call this a **continuation-preserving subtree mutation**. It corresponds to the documented selection/mutation pattern while respecting the actual certificate semantics.

## Candidate rule suitable for a later test

A future bounded test should target an internal canonical subtree with one terminal sibling and one deeper sibling. It must construct a full replacement for only the deeper sibling while retaining the terminal sibling unchanged. It should use one syntactic operation at a time:

- **prune:** replace the deeper sibling with a terminal leaf only when a direct semantic check proves that leaf valid;
- **graft:** replace a child with a previously accepted alternative that has the same expected `(M,r)` root;
- **advance:** replace a direct leaf with one `step1` plus a terminal leaf, preserving the same modulus/residue.

The graft already known at `(7,1024,962)` is semantically valid but adds a node, so it does not meet a cost-improvement threshold. The direct prune cases at `(5,256,194)` were already among the rejected immediate-leaf batch. No currently grounded mutation is both distinct and plausibly smaller than the canonical continuation.

## No new test

No new test was launched. A further test would currently either duplicate an already rejected prune pattern or confirm a known higher-cost graft. Neither would provide a credible improvement result.

## What would justify the next test

Provide one of the following before another execution:

1. the original executable `quantum_evolution_forest.py`, especially its actual coherence function and mutation operators; or
2. a concrete remembered candidate transformation that changes a certificate subtree while preserving its expected `(stage,M,r)` interface; or
3. authorization for a narrowly defined continuation-preserving mutation search with a strict objective: only retain semantically accepted candidates with fewer nodes than the canonical subtree.

Any resulting run should keep the direct-terminal, paired-smoke, and 20-candidate batch artifacts immutable and continue to exclude holdout roots 6 and 7.
