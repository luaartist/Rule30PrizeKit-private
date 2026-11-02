# DRAFT — Statement / Intention Audit Sheet: Delta=7 (R30-VM-060)

**STATUS: DRAFT for AGENTX/user review. Not a signed audit.**

- Theorem: `WolframRule30CertificateSoundness.delta7_branch_a_complete_exclusion`
- Source: `Rule30Delta7SliceCertificateChecker.lean` (root, locally committed 99f4266, NOT pushed)
- Source SHA-256: `BB4A6ECAA79BE0959775314E58B44738D54664A06EC97009413875F8B8A79014`
- Elaborated statement (from source): `theorem delta7_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) : ¬ Delta7CandidateSurvivesFor a n`

## Predicate fields → intended boundary equations

`Delta7CandidateSurvivesFor a n` (structure, source line ~2559):

| Field | Formal content | Intended meaning |
|---|---|---|
| `hBranchA` | `2 ≤ n` | Branch A regime: leading-one index at least 2 |
| `hLeadZero` | `∀ i < n, a i = false` | Carrier is zero before the leading one |
| `hFirstOne` | `a n = true` | Leading one at position n |
| `hSecondZero` | `a (n + 1) = false` | Bit after the leading one is zero (u2 = 0) |
| `hGoldenMean` | `∀ i, (a i && a (i+1)) = false` | No two adjacent ones anywhere in the carrier |
| `hBoundary` | `∀ s, subDiag a (2*n+7) 0 s = true ∧ subDiag a (2*n+7) 1 s = true` | Both boundary diagonals at offset 2n+7 evaluate true for every stage s |

`subDiag a M j s = reconLeft a (M + s) (s + j)`. For odd Δ=7 the first
boundary component drives the odd probe column `7 + 2*s` and the second the
even companion (see the Δ=7 result note for the proved probe identities).

## What the theorem DOES say

For every carrier and `n ≥ 2` with the prefix shape above, the two boundary
diagonals at offset `2*n + 7` cannot both be identically true. Proof: mod-16
forests in both `u3` branches (16 roots each), leaves eliminated by
`oddProbe` / `gmCollision`, semantic checker with a proved lift
(`checkLeafSemD7Lift`, rejected leaves enumerated in the Δ=7 result note).

## What the theorem does NOT say

- Nothing about the official kit dynamics or `Problem1` (R30-BR-140 OPEN).
- Nothing about Δ≠7 slices, Branch B/C, or a universal all-n mechanism.
- No prize claim. Root promotion exists locally (99f4266) but is NOT pushed.

## Reviewer sign-off

- [ ] Elaborated statement matches intention (not just the theorem name)
- [ ] Boundary-equation reading (2n+7, both diagonals) confirmed
- [ ] Claim boundary above accepted
