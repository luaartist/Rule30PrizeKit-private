# DRAFT — Statement / Intention Audit Sheet: Delta=8 (R30-VM-060)

**STATUS: DRAFT for AGENTX/user review. Not a signed audit.**

- Theorem: `WolframRule30CertificateSoundness.delta8_branch_a_complete_exclusion`
- Source: `scratch/delta8_lean_port_handoff_20261028_v1/Delta8PortScratch.lean` (SCRATCH ONLY; promotion pending explicit user call, R30-GATE-500)
- Source SHA-256: `A6AF27DEA74A197C2A8DA8E654036631A1A7BE04E21734F8057BAF7F653FB925`
- Elaborated statement (from source): `theorem delta8_branch_a_complete_exclusion (a : Nat → Bool) (n : Nat) : ¬ Delta8CandidateSurvivesFor a n`

## Predicate fields → intended boundary equations

`Delta8CandidateSurvivesFor a n` (structure, source line ~3428):

| Field | Formal content | Intended meaning |
|---|---|---|
| `hBranchA` | `2 ≤ n` | Branch A regime: leading-one index at least 2 |
| `hLeadZero` | `∀ i < n, a i = false` | Carrier is zero before the leading one |
| `hFirstOne` | `a n = true` | Leading one at position n |
| `hSecondZero` | `a (n + 1) = false` | Bit after the leading one is zero (u2 = 0) |
| `hGoldenMean` | `∀ i, (a i && a (i+1)) = false` | No two adjacent ones anywhere in the carrier |
| `hBoundary` | `∀ s, subDiag a (2*n+8) 0 s = true ∧ subDiag a (2*n+8) 1 s = true` | Both boundary diagonals at offset 2n+8 evaluate true for every stage s |

`subDiag a M j s = reconLeft a (M + s) (s + j)`. For even Δ=8 the boundary
components are proved equal to the even probe column `8 + 2*s` (first) and
the odd probe column `9 + 2*s` (second) at depth `2*n + 8 + s`
(`rawWave_even_probe8`, `rawWave_odd_probe8`); note the even/odd order is
swapped relative to Δ=7.

## What the theorem DOES say

For every carrier and `n ≥ 2` with the prefix shape above, the two boundary
diagonals at offset `2*n + 8` cannot both be identically true. Proof: mod-32
forests in both `u3` branches (138 + 84 = 222 nodes, 32 roots each), two-step
odd-probe terminal, semantic checker with a proved lift
(`checkLeafSemD8Lift`; exactly 3 rejected leaves, all `oddProbe` with `r < 2`,
enumerated in the Δ=8 result note). Wolfram BFS regenerates byte-identically.

## What the theorem does NOT say

- Nothing about the official kit dynamics or `Problem1` (R30-BR-140 OPEN).
- Nothing about Δ≠8 slices, Branch B/C, or a universal all-n mechanism.
- No prize claim. The file is scratch-only; promotion is a separate
  user-called step (R30-GATE-500) and did NOT happen in this cascade.

## Reviewer sign-off

- [ ] Elaborated statement matches intention (not just the theorem name)
- [ ] Boundary-equation reading (2n+8, both diagonals, even-then-odd probes) confirmed
- [ ] Claim boundary above accepted
