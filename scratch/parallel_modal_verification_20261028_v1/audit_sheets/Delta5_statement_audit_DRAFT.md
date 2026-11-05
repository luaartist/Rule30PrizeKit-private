# DRAFT — Statement / Intention Audit Sheet: Delta=5 (R30-VM-060)

**STATUS: DRAFT for AGENTX/user review. Not a signed audit.**

- Theorem: `WolframRule30CertificateSoundness.delta5_branch_a_complete_exclusion`
- Source: `Rule30DeltaSliceCertificateChecker.lean` (root, committed 6e88dd8)
- Source SHA-256: `B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1`
- Elaborated statement (from source): `theorem delta5_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) : ¬ Delta5CandidateSurvivesFor a n`

## Predicate fields → intended boundary equations

`Delta5CandidateSurvivesFor a n` (structure, source line ~1006):

| Field | Formal content | Intended meaning |
|---|---|---|
| `hBranchA` | `2 ≤ n` | Branch A regime: leading-one index at least 2 |
| `hLeadZero` | `∀ i < n, a i = false` | Carrier is zero before the leading one |
| `hFirstOne` | `a n = true` | Leading one at position n |
| `hSecondZero` | `a (n + 1) = false` | Bit after the leading one is zero (u2 = 0) |
| `hGoldenMean` | `∀ i, (a i && a (i+1)) = false` | No two adjacent ones anywhere in the carrier |
| `hBoundary` | `∀ s, subDiag a (2*n+5) 0 s = true ∧ subDiag a (2*n+5) 1 s = true` | Both boundary diagonals at offset 2n+5 evaluate true for every stage s |

where `subDiag a M j s = reconLeft a (M + s) (s + j)`, and `reconLeft` is the
standalone left-reconstruction wave (proved equal to `rawWave` on the relevant
domain by `reconLeft_eq_rawWave`).

## What the theorem DOES say

For every binary carrier `a : Nat → Bool` and every `n ≥ 2` with the prefix
shape above (zeros, then a leading one, then zero, no adjacent ones), the two
boundary diagonals at offset `2*n + 5` cannot both be identically true: the
Δ=5 slice survival predicate is uninhabited. The proof is a finite dyadic
residue-class certificate (mod-8 forest, 8 roots) whose leaves are terminal
eliminations (`oddProbe` / `gmCollision`) checked by a proved-sound semantic
stage runner.

## What the theorem does NOT say

- Nothing about the official kit dynamics (`Ruliology...Rule30Jen.cell`,
  `Rule30Prize.Problem1`): no bridge theorem is proved (R30-BR-140 OPEN).
- Nothing about slices Δ≠5, nothing about Branch B/C, nothing about all-n
  universal mechanisms (R30-BR-120 OPEN).
- No prize claim (R30-SUB-160 NOT CLAIMED).

## Reviewer sign-off

- [ ] Elaborated statement matches intention (not just the theorem name)
- [ ] Boundary-equation reading (2n+5, both diagonals) confirmed
- [ ] Claim boundary above accepted
