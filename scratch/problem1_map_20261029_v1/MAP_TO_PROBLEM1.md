# Map: what we have vs. the actual Problem 1

> **SCOPE CORRECTION (2026-10-29, after reading the code):** the whole
> Delta / Branch A-B-C chain is stated in a frame where the center column
> is the alternating `1,0,1,0..` (see `reconLeft a 0 r = (r even)` and the
> theorem-map header "surviving shifted **Period-2** boundary equations").
> It therefore attacks **period 2 only** (the open question `Q01` in
> `Rule30PeriodTwo.lean`), not arbitrary periods. Per `lean/README.md`
> "Status by period": P=1 proved; no eventual period P<=4096 with
> transient<=8192; any period needs T+P>=16359; period 2 reduced to Q01
> (open); period 3 and 4 reduced to other open conditions; longer periods
> open. Even a finished Delta chain plus bridge would close period 2, not
> Problem1. `reconLeft` itself was differential-tested against the Rule 30
> update rule: 0 violations (200 random carriers, depths 2-29).

Date: 2026-10-29. Status: DRAFT, scratch only. No claim of solving anything.
Written plainly on purpose. If a line says OPEN, it is open.

## The target (what a prize judge would check)

`comparator/Rule30Challenge.lean` names the official statements:
`problem1`, `not_problem1`, `problem2`, `not_problem2`
from `Ruliology.CellularAutomata.Rule30Prize`.
A real submission = a module `Rule30Submission` proving one of them,
checked by `lake comparator` against that official file.

**Never run. No `Rule30Submission` exists. Official result: NONE.**

## The chain we would need

```
Problem1 (official, Rule30Prize)
  ^
  |  [A] BRIDGE R30-BR-140   OPEN (critical)
  |      official `center` eventually periodic
  |      => normalized Branch A / B / C candidate
  v
Branch A  (candidate shape A)        Branch C  (even k0>=4, z=2)
  ^                                    ^
  | [B] universal mechanism            | [C] R30-BR-130  OPEN
  |     R30-BR-120  OPEN               |
  v
Fixed-Delta slice exclusions (finite rungs)
  Delta 5   DONE   (checker + comparator, sandboxed)
  Delta 6   DONE   (Thm 157, standard axioms)
  Delta 7   DONE   (checker + comparator, sandboxed)
  Delta 8   PARTIAL (scratch port passes; promoted root file
                     has no theorem of that name; equivalence unchecked)
  Delta 9   OPEN   (Wolfram outline only: 485 rows)
  Delta 10  OPEN   (Wolfram outline only: 373 rows)
  Delta 11  OPEN   (Wolfram outline only: 1,367 rows)
  Delta 12+ nothing
```

## Node-by-node status

| Node | What it is | Status | Evidence | What it does NOT show |
|---|---|---|---|---|
| Delta5/7 Branch A | finite exclusion theorem | Verified | axioms clean; real `lake comparator` exit 0, sandboxed (WSL, bwrap 0.8.0) 71s/135s | nothing about official Problem1 |
| Delta6 | Thm 157 in BitCollapseTransfer | Verified | standard axioms | same |
| Delta8 | scratch `Delta8PortScratch.lean` | Scratch-verified | comparator sandboxed 168s; Modal unsandboxed | root file equivalence unproven |
| Delta9-11 | Wolfram BFS closure | Computed only | `certificates/delta5_to_11_closure_summary_wl.csv` | no Lean port, no kernel check |
| [B] universal Branch A | one argument for all Delta | OPEN | closure stages are irregular: 13,2,12,9,11,8,13 | no pattern to prove |
| [C] Branch C | even k0>=4 case | OPEN | none | everything |
| [A] bridge | link our standalone survival predicates to `Rule30Jen.cell` / `Problem1` | OPEN | none | this is the biggest gap |

## What the comparator certifies and what it does not

It certifies: **our solution proves OUR challenge statement**, with only
standard axioms, accepted by the Lean kernel, in a sandbox (WSL) or
unsandboxed (Modal; weaker isolation, labeled).

It does not certify: that our challenge statement means the real problem.
We wrote both sides. A reviewer must read the challenge files and agree
they say what we think they say. That review has not happened.

Also not certified: the 9 negative controls (sorry / no-axioms / wrong
theorem) were all rejected. That shows the gate works. It does not widen
what the gate covers.

## Why more Modal compute does not move the map

- Delta9-11 ports: cheap (about a dollar-scale). Worth doing for completeness.
  They turn 3 OPEN nodes into 3 more finite rungs.
- They do not touch [A], [B], [C]. A ladder with no proven top is still
  a ladder. Per GATE-530: if stalled on BR-120/130/140, the blocker is
  math, not compute.
- Honest completion estimate: no percentage is defensible. Finite rungs
  done: 4 of 7 tried. Required top-level lemmas done: 0 of 3.

## Side folders reviewed (not on the proof path)

| Folder | What it is | Role for Problem1 |
|---|---|---|
| `parallel_modal_verification_20261028_v1` | 291-job Modal cascade, hash-stability, Delta9-11 outlines | verification infrastructure; outlines are sizing data |
| `extended_path_exploration_20261028_v1` | roadmap: run archive volume, DuckDB, optional Supabase | tooling; correlations are hints only, Lean is the only gate |
| `proof_continuation_cache_bridge_v1` | proof-carrying cache of accepted certificate trees (audit PASS) | engineering reuse; proves nothing new mathematically |
| `earth_time_reference_bridge_v1` | time-reference / qutrit clock audits | no link to Rule 30 proof |
| `point_cloud_schrodinger_audit_v1` | audit says artifacts are several separate models, no single 5D-to-Schrodinger model | no link to Rule 30 proof; do not cite as support |

## On the Yang-Mills / outside-world worry

- Public reports: OpenAI claims a Lean-formalized existence result for 4D
  Yang-Mills (not a mass gap), under committee review, files not public.
  Nothing public ties it to Rule 30. Rule 30 prize is a separate $30k pool.
- Nobody can "walk in" on Problem 1 without closing [A], [B], [C]. We
  haven't either. Neither side has shown it.
- Practical protection: make the Zenodo record public with scoped wording
  ("machine-checked partial results, Delta 5-8, comparator-verified, mode
  stated"). That timestamps what exists without overclaiming.

## Next actions, ranked by value to the real problem

1. **[A] Bridge R30-BR-140.** Formalize: official center periodic implies
   a normalized candidate our predicates apply to. Highest value, lowest
   compute need. Needs math/formalization, not servers.
2. Outside human review of the challenge files (Lean Zulip / Wolfram
   community). Closes the "we wrote the comparator" hole.
3. Resolve Delta8 root-vs-scratch theorem equivalence.
4. Delta9-11 ports on Modal (parallel, scratch). Completeness only.
5. [B] and [C]: only if a new idea appears. More rungs will not supply it.
