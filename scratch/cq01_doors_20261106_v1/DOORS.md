# The doors for `CQ01Empty`, corrected

`definition_audit.py` → `definition_audit.json`, `audit.txt`. This pass corrects two of my own errors,
one claim in the door analysis, and one theorem.

## 1. Two errors of mine, both in the same family

**1a. `-SimpleMatch` with `|`.** I reported that `altCol` / `emptyCol1Trace` / `GateTrap` / `Next35`
were "absent from the tree". The command was

```powershell
Select-String -Pattern 'emptyCol1Trace|altCol|GateTrap|Next35' -SimpleMatch
```

`-SimpleMatch` turns off regex alternation, so that searched for the **literal string**
`emptyCol1Trace|altCol|GateTrap|Next35`. Nothing matched, and I read the empty result as evidence of
absence. Corrected inventory, by regex:

| name | present? | where |
|---|---|---|
| `altCol` | **yes** | Rule30Coupled, Rule30FiniteConfigs, Rule30PeriodTwoCoupled, Rule30PeriodTwoSideways |
| `def drv` | **yes** | `Rule30Ether.lean:387` |
| `def u` | **yes** | `Rule30PeriodTwoSideways.lean:280` |
| `def Psi`, `def R2`, `u_R2`, `def Meets` | **yes** | same file, 283 / 336 / 338 / 366 |
| `CQ01_iff_Psi` | **yes** | :302 |
| `not_finSupp_Psi_of_eventuallyPeriodic` | **yes** | :314 |
| `not_finSupp_Psi_of_R2` | **yes** | :348 |
| `def CQ01Empty`, `CQ01Empty_of_CQ01`, `CQ01Empty_iff` | **yes** | :463 / :465 / :470 |
| `Rule30GateTrap`, `Q01Gap` | **absent** | the `Trap` hits are `Rule30EtherTrap` / `EtherTrap*`, a different object |
| `Unbounded010`, `cq01Empty_of_unbounded_driver` | **absent** | — |
| `emptyCol1Trace` | **absent** | the object is `u`, not a stored trace |

**1b. `\u2192` inside a raw-string regex.** `r"...Nat \u2192 Bool..."` searches for the literal text
`\u2192`, not for `→`. Caught immediately by the audit script failing to find `def drv`; fixed by
locating blocks by marker line instead of by regex. Same species as 1a: the tool ran, the output
looked like a finding.

Neither of these changed a number. Both changed what I asserted about the state of the tree, which is
what the door analysis rests on.

## 2. The object is now definitional, not inferred

```
def drv (c x : Nat → Bool) : Nat → Nat → Bool
  | 0, p => if p = 0 then c 0 else x p
  | t + 1, 0 => c (t + 1)
  | t + 1, p + 1 => rule (drv c x t p) (drv c x t (p + 1)) (drv c x t (p + 2))

def u (R : Nat → Bool) (s : Nat) : Bool := drv altCol R (2 * s + 1) 1
theorem altCol_even (s) : altCol (2 * s) = true
theorem altCol_odd  (s) : altCol (2 * s + 1) = false
```

`u_empty = u ∅`. The audit reads those lines out of the source and checks the exporter against the
four parameters that define the object — driver = index 0, update reads `(p, p+1, p+2)`, observable =
index 1, sample time = `2s+1`:

```
ok    driver is index 0 of drv
ok    cell p+1 at t+1 reads (p, p+1, p+2) - left, self, right
ok    u is drv altCol R at time 2*s+1, index 1
ok    altCol is black at even times
ok    altCol is white at odd times
ok    Psi's free bits are the complement of u
driver vs altCol (even black) on t < 60 : 0 mismatches
horizon s <= 1198: 8/8 checkpoints, post-onset alphabet [3, 5], 225 gaps
```

So the 8/8 agreement is **expected**, not lucky, and future measurements of `u ∅` need no checkpoint
validation — the definition is the authority. `CQ01Empty` is `¬ FinSupp (Psi empty)`.

## 3. The door table, corrected

| door | lemma in the tree? | status |
|---|---|---|
| **D1** `not_finSupp_Psi_of_eventuallyPeriodic` | **yes**, `:314` | needs `EventuallyPeriodic (u ∅)`. Every measurement points away from that premise, but see §4: it cannot be refuted. **Closed by judgement, not by theorem.** |
| **D2** `Q01Gap` → `CQ01Empty_of_Q01Gap` | **no** | procurement, as documented |
| **D3** `Unbounded010` → `cq01Empty_of_unbounded_driver` | **no** | procurement **as well** — its *statement* is missing, not just its proof |
| *D0* `not_finSupp_Psi_of_R2` | **yes**, `:348` | not a fourth door; see below |

**Why D0 is not a freed door.** The docstring of `not_finSupp_Psi_of_R2` offers
`CQ01Empty` from the right half `11`, "which the white right half becomes two steps later". Both
halves of that are true and I verified them: `R2 ∅ = drv altCol ∅ 2 = (1,1,0,0,…)`, i.e. `11`. But
`u_R2 : u (R2 R) s = u R (s + 1)` says the `u`-sequence of the shifted right half is the *same
sequence, shifted one place*. So the `R2` reduction moves between instances of one family whose
difficulty is shift-invariant. It restates the problem in a different time frame; it does not open a
route.

**Consequence for "what we need".** "D3, or procurement for D2" reads as if D3 were available and only
D2 needed fetching. It is not: **both** remaining options require work that is absent from the tree —
D3 a statement plus a proof, D2 a file. Nothing in the tree can be instantiated for either today.

## 4. D1 cannot be refuted — the "growth with no ceiling" is a saturated measurement

`GAP_LANGUAGE.md` asserts `p(n)` grows like `n^{2.25}` with no sign of a ceiling, and concludes the
theorem "the `{3,5}` gap sequence is not eventually periodic". That conclusion does not follow, and the
measurement itself stops right where it stops being informative.

For a sample of 225 gaps, the number of distinct length-`n` factors is at most `226 − n`. Measured on
`u(0..1198)`, post-onset gaps only:

| n | 5 | 10 | 15 | 20 | 22 | 24 | 26 | 28 | 30 | 35 | 40 | 50 | 60 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `p̂(n)` | 9 | 33 | 87 | **157** | 176 | 186 | 190 | 192 | 192 | 191 | 186 | 176 | 166 |
| ceiling `226−n` | 221 | 216 | 211 | 206 | 204 | 202 | 200 | 198 | 196 | 191 | 186 | 176 | 166 |
| `p̂/ceiling` | .04 | .15 | .41 | **.76** | .86 | .92 | .95 | .97 | .98 | **1.00** | 1.00 | 1.00 | 1.00 |

From `n ≈ 35` onward **every factor of that length is distinct**: `p̂(n) = 226 − n` exactly, at the
sample ceiling. Beyond that point `p̂` is pinned to a falling bound and says nothing about the infinite
word. So:

- The exponent `n^{2.25}` is a fit over `n = 5…20`, ending at **76% of the ceiling**. The document's
  saturation check (`n = 10, 12, 20`) stops precisely where saturation begins; at `n = 35` the
  measurement is fully saturated.
- "Unsaturated" is not evidence against periodicity — it is the absence of evidence *for* it, which is
  a different thing. A word with a very long period looks exactly like this at these lengths.
- Logically: `p̂(n) ≤ p(n)`, so growth of `p̂` is a *lower* bound. Morse–Hedlund bounds `p(n)` above
  only for eventually periodic words. A large measured `p̂(n)` therefore says `P + T ≥ 157`; it says
  nothing about whether a period exists.

**So the correct status of D1 is:** its premise `EventuallyPeriodic (u ∅)` is unsupported, every
measurement points away from it, *and no finite measurement can refute it* — "eventually periodic" is
not finitely falsifiable. The same standard I applied to the centre column ("a prefix refutes
hypotheses, it cannot establish a negative over all pairs") applies here, and `GAP_LANGUAGE.md` does not
apply it. This is the **sixth** error in the same family as `p(9) = 9`: a measurement taken in the one
regime where it could not support the conclusion.

## 5. The open `(3,3)` question, answered

`GAP_LANGUAGE.md` asked whether the single `(3,3)` sits at the very start of the post-onset range.
Almost, and not quite:

```
post-onset gaps: 225, alphabet [3,5], counts {3:38, 5:187}
(3,3) pairs: exactly one, at positions 151 -> 154 -> 157
the first post-onset gap is 146 -> 151, size 5
```

So the two consecutive 3-gaps are the **second and third** gaps of the post-onset range, preceded by a
5 and followed by 5s. `33` is rare but permitted, and its single occurrence is a boundary phenomenon —
consistent with a one-off transient at the onset rather than a genuine order-2 restriction.

## 6. What survives from the previous two passes

| claim | verdict |
|---|---|
| post-onset gap alphabet is `{3,5}`, 225 gaps at horizon 1199, 8/8 checkpoints | **stands** (independently reproduced here) |
| pre-onset alphabet `{2,4,5}`, counts `{2:21, 4:1, 5:20}` | **stands** |
| the onset is exactly `s = 146` / physical time 293 | **stands** |
| period-7 appearance is a real 140-step shadow dying at 146 | **stands** |
| `u ∅` is the object in the tree, not a reconstruction | **strengthened** to definitional (§2) |
| `p_u(9) = 9` | **retracted**, as before |
| "the `{3,5}` gap sequence is not eventually periodic" | **not established** — the measurement saturates (§4) |
| "D1 is refuted" | **wrong** — D1 is closed by judgement on a premise, which is a different thing |

Note the shape of D1 as a door: `EventuallyPeriodic (u ∅) → ¬ FinSupp (Psi ∅)`. It is **one-way**. If
the premise is true, it delivers `CQ01Empty`. If the premise is false, the implication is vacuous and
delivers nothing. There is therefore no contradiction route either: periodicity of `u ∅` would *give*
the answer, not clash with anything proved. So "closed" is right about the route, and "refuted" was
wrong about the premise — and the premise is not something finite data can settle.

## 7. The corrected sentence

> For `CQ01Empty`: D3 requires a statement and a proof that are not in the tree; D2 requires a file that
> is not in the tree; D1 requires a premise that every measurement points against and that no finite
> measurement can refute. Nothing available today instantiates any of the three.

The difference from the previous version is not stylistic. "D3, or procurement for D2" implies one live
option exists; in fact both live options need work that is absent, and the third is closed by judgement
rather than by theorem.

## 8. What would actually close D1

1. **A proof of aperiodicity of `u ∅`** — or of its `{3,5}` gap sequence — i.e. an infinite-family
   argument, not a longer measurement. That would make the door provably vacuous rather than
   conjecturally so.
2. **A finitely checkable sufficient condition that implies aperiodicity** for this class of driven
   traces. That would itself be a theorem worth having, and it is the only way a finite computation can
   ever bear on the question.
3. **Nothing else.** More symbols move `P + T ≥ 157` upward, which is real progress on a lower bound
   and no progress on the door.


