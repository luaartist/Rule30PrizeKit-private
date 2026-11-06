# Consumer audit — which theorem could consume the finite-state branch?

> **RETRACTED IN PART.** This audit was scoped to `scratch/recurrence_target_20261105_v1/` but concluded
> "neither exists" without qualifying the scope. Searching the **public kit** (586 Lean files) shows 1230
> occurrences of `EventuallyPeriodic`, including a large equivalence web and conditional producers of
> non-periodicity. See the correction at the end. The per-candidate analysis below is valid *for the
> scratch branch*; the "retire" verdict is **not** established.

The pause rule requires a **named consumer** whose conclusion needs the branch's *stronger* product. This
audit tests each candidate. Result: **none passes**, and the reason is structural rather than accidental.


## What the branch produces, precisely

```
∃ μ d,  0 < d  ∧  ∀ k ≥ μ,  ∀ t,  recon a (k + d) t = recon a k t
```
**conditional on** `∃ T P, 0 < P ∧ ∀ t ≥ T, a (t + P) = a t` — the boundary is eventually periodic in
**time**.

Note the axes: the *premise* is periodicity in `t`; the *product* is periodicity in `k` (depth). Two
different axes, and the product is only as available as the premise.

## What the support route already gives

```
EventuallyPeriodic (u empty)  →  ¬ FinSupp (Psi empty)
```
No depth structure needed. So any consumer of the branch must need something this does **not** supply, and
must not need the same premise this does.

## The structural obstruction

`boundaryOfFree x t = if t % 2 = 0 then true else x (t/2)`. The **even subsequence is constant by
construction** — the branch already gets a period-2 contribution for free. Everything hangs on the odd
positions, i.e. on `¬u_empty`. So:

> the branch's premise reduces to *eventual periodicity of `¬u_empty`*, which is the same bridge the
> support route needs.

Consequence: **any consumer requiring the branch also requires the bridge; and once the bridge is in hand,
the support route yields `CQ01Empty` without any of the branch's machinery.** That is why the branch has no
consumer — not because nobody has looked, but because its premise subsumes its usefulness.

## Candidate-by-candidate

| # | candidate consumer | needs branch's product? | verdict |
|---|---|---|---|
| C1 | `Unbounded010` via *periodic occurrences*: depth periodicity gives `Occurs010 d (K+d) ⟺ Occurs010 d K`, so one occurrence at `K ≥ μ` yields unbounded | yes, genuinely | **fails on premise**: needs the same periodic-boundary bridge; with the bridge, support route already gives `CQ01Empty`, so the branch is redundant. Also needs the `K = 3` occurrence to fall in the tail (`≥ μ`), which is unproved |
| C2 | `lam a` eventual periodicity: column equality at `t = 0` gives `lam a (k+d) = lam a k` | yes — **this is the one genuinely novel consequence** | **fails on conclusion**: eventual periodicity of `lam` constrains support in *neither* direction. Period-1 all-true tail gives infinite support; a period-2 tail with a zero phase gives finite support. Verified computationally (TEST 1). So it cannot deliver `¬ FinSupp` |
| C3 | reverse use — derive a *contradiction* from `lam` eventual periodicity | no, uses the product contrapositively | **fails on availability**: no proved fact contradicts `lam` eventual periodicity. `not_periodicCenterSub25Witness` closes a witness family, not this |
| C4 | full-column equality as an end in itself | yes | **no consumer named.** Strengthening for its own sake is exactly what the concentration rule forbids |
| C5 | a `T_W` / tree argument | no | **scope mismatch**: `T_W` is a tree over free bits with an avoidance predicate; the branch speaks about periodic boundaries. Different objects, no arrow |
| C6 | `Q01Gap` / gate trap (class G2) | no | **different premise class**, and `Rule30GateTrap` is not in the build. Reaching it is not work on this branch |

## The two sub-tests, scored

| candidate | supplies a conclusion support does not? | has a theorem consuming it? |
|---|---|---|
| C1 | yes (depth structure) | yes — but its premise subsumes the whole branch |
| **C2** | **yes — `lam` eventual periodicity is genuinely new** | **no** |
| C3 | n/a | no |
| C4 | yes | **no** |
| C5 / C6 | no | n/a |

**C2 is the only candidate that clears the first half.** The branch does prove something the support route
cannot express: eventual periodicity of the reconstructed left row along the diagonal. But TEST 1 shows
that conclusion is compatible with both finite and infinite support, so no support-oriented consumer can
use it — and no other consumer has been named.

## Honest conclusion

The branch is not one integration step away from usefulness. It produces a real, novel conclusion
(`lam` eventual periodicity) whose only plausible use — constraining support — it demonstrably cannot
serve, and whose premise duplicates the premise that already makes it unnecessary.

**Recommended: retire rather than pause-as-unfinished.** If it is revived, the trigger must be specific:
a theorem that consumes *eventual periodicity of the reconstructed left row*, or a fact contradicting it.
Neither exists in this record.

## Reproduction

TEST 1 — eventual periodicity does not constrain support: a period-1 all-true tail gives infinite support;
a period-2 tail with a zero phase gives finite support. Both are eventually periodic. No constraint.

TEST 2 — diagonal equality is strictly weaker than column equality: `A = (0,1,0,0)`, `B = (0,0,1,1)` agree
at `t = 0` and differ elsewhere. So the decoder is genuinely needed for C4, and C4 has no consumer.
