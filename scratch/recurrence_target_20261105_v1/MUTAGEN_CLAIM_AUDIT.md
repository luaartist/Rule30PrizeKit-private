# Audit of the Mutagen / CertTree claims

Checked against the file on disk at `7b961f9`, not against the report's prose.

## What is real

`Rule30DeltaSliceCertificateChecker.lean` at repo root, 119,248 bytes:

| declaration | line | status |
|---|---|---|
| `inductive CertTree` | 559 | ✅ exists |
| `def checkCertTree (leafOk : Nat → Nat → Nat → TerminalReason → Bool)` | 575 | ✅ exists |
| `theorem checkCertTree_sound (Survives : Nat → Prop)` | 628 | ✅ exists |
| `def delta5Tree0 … delta5Tree7` | 818–917 | ✅ exists (8 trees) |
| `def checkLeafSem (s M r : Nat) (reason : TerminalReason) : Bool` | **2451** | ✅ exists |
| `theorem checkLeafSem_sound` | 2486 | ✅ exists |

## What is wrong in the supplied summary

| claim | actual |
|---|---|
| `checkLeafSem` at L604–611 | **L2451** |
| `evalPeriodicPair` at L525–553 | **0 matches** — does not exist |
| `checkOddProbeSem` | **0 matches** — does not exist |
| `checkGmCollisionSem` | **0 matches** — does not exist |
| file is 2,546 lines | **2,375 lines** |
| SHA-256 `5448d253a6fb144d…2470aa` | **`B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1`** |

The byte size matches but the line count is 171 lines smaller and the digest differs. So the quoted
hash belongs to an **earlier revision**; the file has since been trimmed. The summary's provenance gate
("Verified 100 % against disk logs") holds for the transcript and for the `CertTree`/`checkLeafSem`
*names*, but **not** for the line numbers, the three predicate names, or the hash of the file as it
exists now.

Note also that the session's own log records
`Ran fast git grep for checkTree and checkLeafSem in the three Rule30 repos · Exited with code 1`
— code 1 means *no matches* — immediately before the summary cites those names with line numbers. The
contradiction was in the source material, and the names do resolve against the repo-root file; it was
the grep's search path that missed it.

## What genuinely transfers to the current work

The **architecture**, not the dataset. `CertTree` is structurally the same object as the avoidance
tree `T_W` in `recurrence_target_20261105_v1`:

| `CertTree` (delta-slice) | `T_W` (rigidity-only recurrence) |
|---|---|
| node `(s, M, r)` = dyadic class `n ≡ r (mod M)` | node = free-bit prefix of length `n` |
| `.split2` extends the prefix by one bit | append one bit |
| leaf tag `.oddProbe` prunes a whole cylinder | leaf = a determined `010` |
| `checkCertTree leafOk` walks the tree | survivor enumeration |
| `checkCertTree_sound` turns a fully pruned finite tree into "no candidate survives" | **this is the missing shape** |

So the transferable asset is the *soundness pattern*: a finite, fully-pruned tree yields a universal
statement. That is exactly what a `T_W` termination proof would need to produce, and the repo already
demonstrates the shape works.

## What does not transfer, and must not be cited as evidence

The Mutagen five-stage method is a RandomForest trained to predict which branching action yields a
smaller *verified* subtree. It is a **search heuristic**. It is not:

- a proof of anything;
- evidence about the `T_W` tree;
- evidence that rigidity is or is not sufficient for recurrence;
- task performance in the sense the earlier review demanded.

Using it to *order* branches while exploring `T_W` would be a legitimate exploration aid. Promoting a
heuristic choice into a certificate would repeat the error this sequence has already corrected three
times (leaf turnover, frontier growth, finite prefix avoidance).

## Consequence for the ledger

Unchanged. R7 open; R6 (`RecurrenceObligation`) open. The only thing this audit adds is a proven
usable *shape* for a future certificate (`checkCertTree_sound`), and a warning that three predicate
names circulating in the hand-off material do not exist in the current file.
