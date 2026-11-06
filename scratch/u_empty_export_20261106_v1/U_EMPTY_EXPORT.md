# `u_empty`: the prefix survives; the inference does not

`u_empty_export.py` → `ue_certificate.json`, `u_empty_154.txt`, `u_empty_341.txt`.

## 0. First, my error

I recorded that this object "cannot be reproduced locally" because `emptyCol1Trace`, `altCol`,
`Rule30GateTrap` and `Next35` are absent from the tree. Re-checked here: neither name occurs in any
`.lean` file, including the 1.7 MB ones. That is true of the **exporter** and false of the **object** —
the recurrence is computable directly from `Rule30Jen.cell`. Absence of a Lean definition is not
unavailability of the sequence, and I conflated the two. The exporter below is independent Python
built from the stated recurrence; it is not a Lean equality certificate for `emptyCol1Trace308`.

Recurrence implemented (S0): boundary index 0 driven by `altCol`, black at even physical times;
indices ≥ 1 white at `t = 0`; observable at index 1; `u(s)` read at physical time `2s+1`; one rightmost
cell discarded per update, only complete neighbourhoods.

Two independent implementations of it — shrinking window and white padding — agree on `s ≤ 153`
with **0 disagreements**.

## 1. Your checkpoints, all reproduced

| s | Wolfram | this exporter |
|---|---:|---:|
| 0, 1, 2 | 1, 0, 0 | 1, 0, 0 |
| 146 | 1 | 1 |
| 151 | 1 | 1 |
| 153 | 0 | 0 |
| 154 | 1 | 1 |
| 157 | 1 | 1 |

```
first 64: 1000101000010100001010000101000010100001010000101000010100001010
N=310 vs N=700, s <= 153           : 0 disagreements
gaps with first position >= 146 and second <= 300 : 26 fives, 7 threes, 0 others
p_hat on u(0..153), n = 1..12      : [2, 3, 5, 7, 9, 9, 9, 9, 9, 9, 9, 9]   (identical to yours)
first period-7 mismatch            : s = 146, u(146)=1 vs u(153)=0        (identical to yours)
```

So the prefix is not the problem, and neither is the shrinking window.

## 2. The plateau is worse than a near miss — it is horizon-locked

On the longer export `u(0..340)` the same measurement gives:

```
p_hat, n = 1..12 : [2, 3, 5, 8, 11, 13, 16, 19, 22, 25, 28, 31]
```

At `n = 9` that is **22**, not 9. So `p_u(9) = 9` is not merely unproven by the 154-prefix, it is
**refuted** by 187 further symbols. (Even the tail of the 341-export is horizon-dependent: it gives 31
at `n = 12`, and the 10,001-symbol export of §5 gives 32 — the count is still climbing with the
horizon, which is exactly the point.) The plateau is what a short prefix of a sequence with
`p̂(n) ≈ 3n` growth looks like when `n` is large relative to the horizon. This is a stronger statement
than "the promotion of `p̂` to `p` was invalid": the promoted value is wrong.

Note also `p̂(12) = 31 > 12`, so Morse–Hedlund's criterion `p(n) ≤ n` is not met on any prefix here.
That is necessary, not sufficient, and proves nothing either way about eventual periodicity — it only
means no periodic certificate is available from counting at this horizon.

## 3. The period-7 shadow has a precise lifetime, and it ends where the note says the trap begins

`u(s) = u(s+7)` holds for **every** `6 ≤ s ≤ 145` — 140 consecutive comparisons — and fails first at
`s = 146`. That is the "strikingly period-7-like" appearance, and it is real, not an illusion.

Because `u(s)` is sampled at physical time `2s+1`, the failure at `s = 146` is physical time **293**,
which is exactly the `t = 293` at which `PROBLEM1_CLOSURE_SKETCH_AND_WALL_GATE_20261105.md` records
`u_empty` entering the 829-state trap of `Rule30GateTrap`. Either that is a coincidence or the two are
the same event seen from two sides. I cannot check the trap — the module is absent — so this is
reported as a **numerical coincidence worth chasing**, not as a verification.

The gap alphabets line up with the same boundary:

```
gaps with first position <  146 : {2: 21, 4: 1, 5: 20}
gaps with first position >= 146 : {3: 9, 5: 33}     (no other values)
```

So the earlier gaps did not *violate* the post-onset theorem — they predate the onset. Relabelling it
as "post-146" is the right fix, and the pre-onset alphabet is {2,4,5}, not {3,5}.

## 4. The export cost exactly one symbol

The first gap of 3 is `151 → 154`. The 154-symbol prefix ends at index 153, i.e. **one symbol short of
the first counterexample to the period-7 appearance**. And the width was never the constraint: 310
cells support index 1 out to physical time 309, i.e. `s ≤ 154`, with `s = 157` needing only `N ≥ 316`.
Coverage was fine; the horizon was chosen 154.

## 5. A 65× longer horizon: the plateau is not a plateau, it is a slope

Pushed to `s ≤ 10,000` with a second, independent implementation (bitset-packed, driver forced at bit 0
— it agrees with the array version on `s < 154` with **0 disagreements**, so this is a connector and
not a convenience):

```
p_hat(n), n = 1..40 :  2 3 5 8 11 13 16 19 22 25 28 32 36 39 42 45 48 51 54 57
                       60 64 68 72 76 80 85 90 95 101 107 114 121 128 135 142 150 158 166 175
p_hat(n)/n at n = 12, 20, 30, 40 : 2.67, 2.85, 3.37, 4.38
n with p_hat(n) > n              : 40/40
```

Two readings, both final for this horizon:

- `p̂(9) = 22`, not 9. The "plateau" was entirely a 154-horizon artefact, as you said.
- `p̂(n)/n` is **increasing** (2.67 → 4.38), not creeping down toward Morse–Hedlund's threshold of 1.
  At this depth no counting argument can produce `p(n) ≤ n`; the observed growth is strictly
  super-linear in this range. That does not prove `p_u(n) > n` for all `n` — it shows that the counting
  route would need a different kind of input than "look at prefixes and hope the ratio drops".

## 6. The onset is exactly `s = 146` — three observations, one event

```
last gap outside {3,5}                          : (144, 146, size 2)
first position after which every gap is 3 or 5   : 146      = physical time 293
period-7 shadow (u(s) = u(s+7), 6 <= s <= 145)   : dies at 146, u(146)=1 vs u(153)=0
closure note, trap entry                         : t = 293
pre-onset gap alphabet {2: 21, 4: 1, 5: 20}      : post-onset sample 2106 gaps, all 3 or 5
```

So this is not three coincidences but one phase transition, and it is localized to a single physical
time: **293**. The period-7 appearance, the gap alphabet, and the claimed 829-state trap all change
there. That is much sharper than "suspect sequence", and it is the thing worth proving.

What it is not: a verification of the trap. `Rule30GateTrap` is absent from the tree, so the equality
`t = 293` between my export and the note's number is a numerical match between two computations, one of
which I cannot inspect. The next check has to close that: find the 829-state / 16-column signature in
the driven-half state at `t = 293` and see whether the transition is *caused* by the trap.


## 7. Certified statements about the object itself

The exported trace now feeds `cq_probes.py --trace`, the validated adaptor (self-checked against its
bit-based probe). On `u(0..340)`:

```
periods scanned 1..120   symbols 341   alphabet 2
periods matching throughout        : none
joint frontier T0 = min L(P)       : 172
  => no period P <= 120 has any transient T <= 172
distinct factors by length         : 1:2, 2:3, 3:5, 4:8, 5:11, 6:13, 7:16, 8:19, 9:22, 10:25, 11:28, 12:31
CERTIFIED: any eventual periodicity of this sequence has P + T >= 31
```

Both numbers are weak **because the trace is 341 symbols**, and the adaptor says so rather than
dressing it up: the counting bound is capped by the trace length and grows with it. This is the
honest form of the claim — certified, finite, and explicitly horizon-limited.

## 8. The retraction, itemised

**Keep.**
- The 154-symbol prefix. Byte-identical to the independent Wolfram computation, and width-stable.
- The factor plateau as a *prefix* measurement: `2,3,5,7,9,9,…` reproduces exactly.
- The post-146 gap statement: `{3,5}` only, 26 fives and 7 threes on `[146,300]`.
- The period-7 appearance as a real 140-step shadow.

**Retract.**
- `p_u(9) = 9`, and with it any inference from a prefix plateau to an infinite-sequence factor count.
  Refuted by the 341-symbol export, not just unsupported by the 154-symbol one.
- My framing that the input was unavailable. The exporter was absent; the object was computable.
- Any suggestion that the shrinking window was the defect. Shrinking and padding agree.

**Still open.** `CQ01Empty`, `Q01Gap`, `3A`. Nothing here bears on them, and the finite frontier and
factor bound above are horizon-limited statements about a 341-symbol trace.

## 9. What is left

Two of the three checks I would have proposed are now done, and both came out sharper than expected:

- ~~Locate the onset exactly.~~ **Done.** The last gap outside `{3,5}` is `144 → 146` (size 2), so the
  onset is `s = 146` / `t = 293` precisely, not by convention. It coincides with the death of the
  period-7 shadow and with the trap time in the closure note.
- ~~Push the horizon.~~ **Done to `s = 10^4`.** `p̂(n)/n` rises (`2.67 → 4.38` over `n = 12…40`), so
  the counting route does not approach Morse–Hedlund's threshold from above; it moves away. Extending
  to `N = 10^5` would firm this up but is unlikely to change the shape.
- **Open: the trap signature.** Scan the driven-half state at `t = 293` for the 16-column / 829-state
  signature of `Rule30GateTrap` and determine whether the phase transition is *caused* by trap entry.
  That is the one step that would convert this from a coincidence between two computations into a
  mechanism, and it needs the absent module or an independent characterisation of the trap states.

Nothing here proves `CQ01Empty` or `Q01Gap`, and the frontier and factor bound of §7 are
horizon-limited statements about a 341- and a 10,001-symbol trace respectively.

## 10. Summary of what changed in this pass

| claim | before | now |
|---|---|---|
| the 154-symbol prefix | suspected unreliable | **confirmed**, byte-identical to Wolfram, width-stable |
| `p_u(9) = 9` | inferred from a plateau | **refuted** — `p̂(9) = 22` at `s ≤ 10^4` |
| factor plateau | a near miss | a 154-horizon artefact with a measured slope (~3.5 symbols per unit `n`) |
| period-7 appearance | a finite-trace illusion | a **real 140-step shadow**, dying at `s = 146` |
| onset of the `{3,5}` gap theorem | "post-146", conventional | **exactly `s = 146` / `t = 293`**, same point as the shadow's death |
| my "input unavailable" | recorded as a blocker | **withdrawn** — exporter absent, object computable |


