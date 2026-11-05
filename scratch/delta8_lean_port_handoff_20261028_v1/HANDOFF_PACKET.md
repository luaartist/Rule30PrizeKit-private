# Delta=8 handoff packet (2026-10-28 v1)

Status: planning packet. Nothing here is a Lean-verified Delta=8 result.
Verification levels remain separate: (1) Delta=5 and Delta=7 standalone Lean
exclusions are verified; (2) Delta=8 is a Wolfram computational certificate
only; (3) the official-dynamics bridge to the kit `cell`/`Problem1` is open.

## Anchors

- Repo: `C:\Users\walla\source\repos\Rule30PrizeKit-private`
- Branch: `chair-ladder-2026-10-23`
- Local HEAD: `99f42666ef2c83f0399c3cd614bd74fc970c1d0e` (2 ahead of origin; push pending user call)
- Remote: `origin/chair-ladder-2026-10-23` = `98263c48da99ce2211944a007ef49e5df79a09a4`
- Wolfram Engine: 14.2.0; Lean: `leanprover/lean4:v4.35.0` via `lake env lean`

## SHA-256 (inputs)

```
B4F4E9811801C6A33EC9A2E270593B1278B89CFC6631AD7408BFFF20BEBC0BE1  Rule30DeltaSliceCertificateChecker.lean (119248)
BB4A6ECAA79BE0959775314E58B44738D54664A06EC97009413875F8B8A79014  Rule30Delta7SliceCertificateChecker.lean (165285)
D2BFD14AE718BAD97A2B6E20A41D8E042A8AC864D47F1BD3933354EB61B7533B  scripts\VerifyDelta5AndSlicesCertificate.wls (24199)
7E59C4D0A1C4021F27A40DEAE36F4DA09741FCEBDB3862F62D9C0B47D171C228  scratch\delta8_bfs_rows_probe_20261028_v1\delta8_bfs_rows.csv (10326)
D6F35C56ECC08EF784F329DEF4E258D4A5E211CCB337FB76F83BC1C237317895  scratch\delta8_bfs_rows_probe_20261028_v1\summary.json (102)
50A19B2DFD7A2CCF71057CEF911474B6A13D5CDD6D2616B45493353A16162479  scratch\delta8_bfs_rows_probe_20261028_v1\run_delta8_rows.wls (15688, derived scratch copy with even-D row recording)
```

## Wolfram Delta=8 certificate (computational only)

`runDeltaBFS[8, 16, True]` (even-D branch). Closed at stage 9; final
anti-diagonals 26, 27 (`8 + 2*9 = 26`, `+1 = 27`). Rows:
222 = 93 `survives` + 94 `eliminated_odd_probe` + 35 `eliminated_GM_collision`.
Stage-0 modulus is 32. Terminal rows: 129; unique
`(stage, modulus, residue, reason)` keys: 126.

Branch split by the free bit `u3` (third character of `u_prefix`):

| u3 branch | rows | survives | terminal rows | unique terminal | max stage | max modulus |
|---|---|---|---|---|---|---|
| `u3=0` (`100...`) | 138 | 63 | 75 | 75 | 9 | 4096 |
| `u3=1` (`101...`) | 84 | 30 | 54 | 54 | 9 | 4096 |

Within either `u3` branch there are ZERO duplicate terminal keys. The three
repeated keys are cross-branch duplicates at stage 0:
`(0,32,0,oddProbe)`, `(0,32,23,oddProbe)`, `(0,32,24,oddProbe)` — each once
under `100` and once under `101`, same reason. Branch labels must be retained;
branch-blind deduplication is not allowed.

## Initialization / coverage: OPEN verification item (not yet established)

Delta=8 is even (`D=8`), so the odd-D parameterization `D=2t+1` does NOT apply
directly. Do not copy the Delta=7 section and change `7` to `8`.

Wolfram side (covered computationally): for even `D`,
`numInitialU = Quotient[D,2] - 1 = 3`, giving the same Golden-Mean-valid
initial prefixes `100` and `101`. Both appear at stage 0, and every stage-0
residue `0..31 mod 32` occurs in each `u3` branch.

Lean side (required; not done): the stage-0 pair is again columns 6,7 with
previous bit `u3` (the initial prefix length is 3, as for Delta=7), so the
*initial-state construction* is expected to be the Delta=7 one:

```
InitD8Pair b :=
  stepPair 7 false (stepPair 6 b
    (stepPair 5 false (stepPair 4 false
      (stepPair 3 false initPeriodicCols12Fixed))))
InitD8Full b := (InitD8Pair b, b)
```

with the free bit `b = u3` entering at `stepPair 6 b`. What must be proved
(names indicative): `ValidStageState8 u s st := ValidPeriodicPair u (6 + 2*s)
st.1 /\ st.2 = u (3 + s)`, and `initD8Full_valid`: every Delta=8 candidate
gives a valid stage-0 state for its own branch bit `relCarrier a n 3`.
Coverage is the case split on that bit. Reusing the Delta=7 initial pair is a
conjecture to verify in Lean, not an assumption: the pair validity proof only
uses `u1=true, u2=false, b=u3`, so it should transfer, but the Delta=8
stage/terminal soundness around it differs (next section).

## Delta=8 indexing (targets to prove, not assumed)

- Survival boundary: `M = 2*n + 8`; probes
  `rawWave u (8 + 2*s) (2*n + 8 + s) = true` (even, forces `u (4+s)`) and
  `rawWave u (9 + 2*s) (2*n + 8 + s) = true` (odd).
- Stage invariant: `ValidPeriodicPair u (6 + 2*s) st.1` with `st.2 = u (3 + s)`
  — same stage indexing as Delta=7; only `dBase = 2*r + 8 + s` and the probe
  columns shift by one relative to the boundary.
- Advance: even column `8 + 2*s` at `dBase` (flip to the forced bit
  `u (4+s)`), then odd step `9 + 2*s`, giving the stage-`s+1` pair
  `(8 + 2*s, 9 + 2*s)` with previous bit `u (4+s)`.
- Terminal `gmCollision`: after the even step, `st.2 && bNext` (adjacent bits
  `u (3+s)`, `u (4+s)` both true), as in Delta=7.
- Terminal `oddProbe` (the Wolfram second probe): differs from Delta=7. The
  odd column is `9 + 2*s`, two steps from the stage pair `(6 + 2*s, 7 + 2*s)`,
  so the checker must first build the flipped even intermediate
  (`stepPair (8 + 2*s)`, flip, `stepPair (9 + 2*s)`) and only then evaluate
  `evalPairCol1 (9 + 2*s)` at `dBase`. Its soundness needs the even-probe
  forcing lemma at `+8` to justify the flip.
- `ValidPeriodicCol.eval_at_progression` must be generalized from `+5`/`+7`
  to `+8` (base-depth and progression arithmetic).
- Lift risk: Wolfram's `nEval` lift fires whenever
  `2*nCand + 8 + s < 10 + 2*s`. The plain Lean terminal guards
  (`8 + 2*s <= 2*r + 8 + s`, resp. `9 + 2*s <= 2*r + 8 + s`) will fail for
  small `r` (certainly some stage-0 leaves). Do NOT assume the Delta=7
  `r = 0`-only lift suffices: enumerate every terminal leaf the plain checker
  rejects, record the first failing leaves with diagnostics (as in the
  Delta=7 `dbgLeaf` route), and prove the lift soundness for exactly the
  rejected cases. The `q = 0` discharge via `2 <= n` works only when the
  leaf residue itself is `< 2`; any other rejected leaf needs its own
  argument.
- Forest: stage-0 modulus is 32, so this needs a mod-32 reusable forest
  theorem and 32 `CertTree` roots per `u3` branch (138 nodes for `u3=0`,
  84 for `u3=1` if the reconstruction uses every row exactly once). Wolfram
  stage transitions include modulus ratios 1 (`step1`), 2 (`split2`) and 4
  (`split4`); the existing `CertTree` supports all three, but the generator
  must assert the exact child counts per parent.

## Port plan (Delta=8), scratch-first

1. Work only in `scratch/delta8_lean_port_handoff_20261028_v1/`.
   Copy `Rule30Delta7SliceCertificateChecker.lean` to
   `Delta8PortScratch.lean` there (it already contains the shared
   `reconLeft`/`rawWave`/`PTree`/`CertTree` machinery). Never edit root files.
2. Add the Delta=8 section: survival predicate at boundary `2*n+8`,
   `Delta8SliceSurvivesBranch b n`, two-branch initial state + coverage,
   even-probe forcing at `+8`, stage advance/terminal soundness with the
   two-step odd-probe construction, mod-32 reusable forest theorem.
3. Generate branch-specific leaf tables + 32 `CertTree`s per branch from the
   CSV (75 leaves for `u3=0`, 54 for `u3=1`; branch labels retained; the
   three cross-branch duplicate keys stay in separate branch forests).
   Prove node-count identities (expected 138 + 84 = 222 if every row is
   used exactly once; report any discrepancy instead of forcing a match).
4. Run per-leaf diagnostics BEFORE the forest `decide` checks (reuse the
   Delta=7 `dbgLeaf` pattern): enumerate every leaf the plain checker
   rejects, classify the failure (runner `none` vs base-depth guard vs
   probe value), and only then design the lift. Prove the lift's soundness;
   do not weaken any acceptance condition.
5. Compile loop in scratch:
   `lake env lean scratch/delta8_lean_port_handoff_20261028_v1/Delta8PortScratch.lean`
   Record stdout/stderr, exit code, elapsed time, and peak memory. Iterate
   until EXIT=0, or stop and report the first blocking lemma precisely.
   Modal (`rule30-lean-check`) only if local checking is too slow/heavy,
   with timings reported first.
6. Promote only on EXIT=0 + axiom audit showing only `propext`,
   `Classical.choice`, `Quot.sound` (no `sorryAx`; no `sorry`/`admit`/
   `native_decide`/`bv_decide`/custom `axiom` in the new section).
   Promotion (new root file, theorem-map update, status note, commit) is a
   separate step on the user's explicit call. No push without a user call.

## Commands (reproduce)

```powershell
cd C:\Users\walla\source\repos\Rule30PrizeKit-private
& 'C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe' -code '$Version'
lake env lean Rule30Delta7SliceCertificateChecker.lean
& 'C:\Program Files\Wolfram Research\WolframScript\wolframscript.exe' -file scratch\delta8_bfs_rows_probe_20261028_v1\run_delta8_rows.wls
```

## Claim boundary

- Delta=5 and Delta=7: Lean-verified standalone exclusions (Delta=5 locally
  committed at `6e88dd8`; Delta=7 promoted at `99f4266`). Neither has been
  pushed.
- Delta=8: Wolfram computational closure only. Lean port pending.
- None of these yet implies the official `Problem1`; the bridge from the
  standalone `reconLeft`/`rawWave` framework to the kit `cell` remains an
  open mathematical obligation and must be proved separately.
- External results (Anthropic 67.25%, OpenAI quasi-RH 7/8) are motivation
  only and are not used as proof ingredients anywhere in this packet.


