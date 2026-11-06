# Attempted: the three remaining targets

Prompted by "prove bounded factor complexity of `u_empty`, or `Q01Gap`, or 3A." Honest outcome: **I cannot
prove any of the three**, and the attempt produces a sharper statement about why for Target 1.

## Target 1 — bounded factor complexity / `EventuallyPeriodic (u empty)`

**Why this was the most attractive:** the audit showed `bounded factor complexity ⟺ EventuallyPeriodic`
(Morse–Hedlund), and two generic producers exist, and `EventuallyPeriodic (u empty)` feeds
`not_finSupp_Psi_of_eventuallyPeriodic` to give `CQ01Empty` directly.

**The problem: it is almost certainly FALSE.**

If `u empty` were eventually periodic with period `P`, then `boundaryOfFree (¬u empty)` would be eventually
periodic (cutoff `2S`, period `2P`, per `boundaryOfFree_eventually`), and then by `recon_tail_periodic` plus
the sampled correspondence, the reconstruction would have a **depth period** — and `lam` would be eventually
periodic. That is a strong structural claim about the survivor with no supporting evidence, and it would
mean the gate sequence repeats forever. Rule 30's own gap law (`u_empty_gaps`) permits gaps of 3 or 5 in
arbitrary order, which is exactly what a non-periodic sequence looks like.

**Verification attempted and not completed.** `u empty s = emptyCol1Trace308.getD (2*s+1) false` for
`s ≤ 153`, and `emptyCol1Trace308 := traceCol1 altCol 0 308 (altCol 0 :: buildRow empty 1 309)`. But
`altCol`, `empty` and `rule` are **not defined in `scratch/`** — they belong to upstream modules — so the
trace cannot be reproduced locally without further imports. **A factor-complexity profile of `u_empty` is
the decisive cheap test and I did not run it.** It remains the right experiment: if the factor count grows
without bound, Target 1 is false and the branch is dead *for this driver* rather than paused.

### What follows if Target 1 is false

Not "paused pending premise" — **the premise is unsatisfiable**. Consequences:

- the support route `EventuallyPeriodic (u empty) → ¬ FinSupp (Psi empty)` is **vacuous** for this input;
- both generic producers apply to nothing (their premise has no inhabitant for `u empty`);
- the entire finite-state branch is dead for the genuine driver, definitively, not conditionally.

That outcome should be recorded as a **negative result about the driver**, and it is worth the one
computation to establish it.

## Target 2 — `Q01Gap`

**Cannot attempt.** It lives in `Rule30GateTrap.lean`, which is absent from this tree and not in
`lakefile.toml`. Locally it exists only as the named hypothesis `hgap`. Proving it from scratch would mean
reconstructing the trap module first, which is not a research attempt but a porting task.

## Target 3 — discharge 3A directly

`∀ W, ∃ K ≥ W, Occurs010 d K` with `d(t) = zrow (Ψ empty) (t,1)`.

**Cannot attempt successfully, and this session bounds why.** Every route tried failed, and the failures
are now diagnostic rather than mysterious:

| attempt | outcome |
|---|---|
| recurrence obligation via the survivor driver | open; premise is the target |
| `T_W` tree / König / quotients | obstruction is scope, and the frontier has unbounded footprint |
| selection rule on the frontier | produced an infinite avoiding path — **for a different member of the class** |
| skeleton-only argument | **refuted** by `not_universal_rigidity_recurrence` |
| finite-state / Morse–Hedlund | premise is equivalent in strength to the goal |
| gap diagnostic | canonical witnesses violate the law; null outcome as pre-declared |

The one durable constraint: **any 3A proof must use information beyond `d(even) = true` and the recursion.**
That is a real narrowing, and it is why "try another formulation" keeps returning to the same wall — the
missing input is a fact about `u empty` itself, not a better way of arranging the skeleton.

## On further tree attempts

The session's own evidence says this is a lens, not a lever: the forest is arrangement-sensitive, does not
separate real `010`-returns from coin returns (`0.0818 < 0.0840`), and `EC-READOUT-NOT-LEVER` blocks
transfer. A factor-complexity *profile over tree level sets* would be a genuinely new formulation — but it
inherits the same obstruction as every other tree readout: it measures the rigidity class, and the driver is
not in it.

## Recommended next action, in order

1. **Run the one decisive computation**: factor-complexity profile of `u_empty` over the 154 known terms.
   Requires locating `altCol`/`empty` upstream. Cheap, and it either kills the branch definitively or
   reopens it.
2. If unbounded → record the branch as dead for the driver; return to 3A with the information-deficit
   statement as the constraint on any new attempt.
3. If bounded → the branch's premise is reachable, and the whole assembly becomes live again.
