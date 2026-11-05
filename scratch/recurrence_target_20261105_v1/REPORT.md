# Recurrence target: named obligation, compiled interface, driver rigidity

Commit `83d8ff1` + this directory. Lean 4.35.0. No forest work, no model change.

## 1. The obligation, named in Lean

```lean
abbrev survivorDriver : Nat → Bool := fun t => zrow (Psi empty) t 1
-- r k := recon survivorDriver k 1

def RecurrenceObligation : Prop :=
  ∃ W0 : Nat, ∀ W : Nat, W0 ≤ W →
    ∃ K : Nat, W ≤ K ∧
      recon survivorDriver (K + 1) 1 = false ∧
      recon survivorDriver (K + 2) 1 = true ∧
      recon survivorDriver (K + 3) 1 = false
```

V3's hypothesis, frozen with the requested coordinate convention: **depth varies
(`K+1, K+2, K+3`), time fixed at 1, driver fixed at `zrow (Psi empty) · 1`.**

## 2. The V3 interface, compiled

```lean
theorem cq01Empty_of_recurrence
    (hforces : ∀ a K, recon a (K+1) 1 = false → recon a (K+2) 1 = true →
                       recon a (K+3) 1 = false → recon a (K+4) 0 = true)
    (h : RecurrenceObligation) : CQ01Empty
```

`lake env lean RecurrenceTarget.lean` → **EXIT=0**:

| declaration | axioms |
|---|---|
| `survivorDriver_self_even` | `[propext, Quot.sound]` |
| `recon_two_eq` | **none** |
| `recon_two_even` | **none** |
| `cq01Empty_of_recurrence_transfer` | `[propext, Quot.sound]` |
| `cq01Empty_of_recurrence` | `[propext, Quot.sound]` |

No `sorryAx`. `hforces` remains a named premise because `Local010Forcing` is out of import scope;
composing it away is what `ConnectionLinks_Composed.lean` already does (V1–V5, EXIT=0). **V3 accepts
`recurrence_theorem` the moment it exists.**

## 3. What is PROVED about this driver (new)

From `alt` (`Rule30ZeroBoundary:628`), `alt_even` (`Rule30PeriodTwoSideways:69`), `Psi_col` (`:291`):

```lean
def alt (f : Nat → Bool) (t : Nat) : Bool := if t % 2 = 0 then true else f (t / 2)
alt_even f s : alt f (2 * s) = true            -- PROVED, for EVERY f
Psi_col R t  : zrow (Psi R) t 1 = alt (fun s => ! u R s) t
```

Therefore:

> **`survivorDriver (2*s) = true` for every `s`** — `survivorDriver_self_even`, compiled,
> `[propext, Quot.sound]`, holding for **every right half**, not just `empty`.

So the driver is rigid at even indices:

```
d = 1, x0, 1, x1, 1, x2, 1, x3, ...        x_s = ! u empty s
```

The `1`s are proved, not hypothesised. Two compiled consequences:

```lean
recon_two_eq  : recon d 2 t = xor (d (t+1)) (d t)                 -- no axioms
recon_two_even: d (2*s) = true → recon d 2 (2*s) = !(d (2*s+1))   -- no axioms
```

Keeping depth and time separate: this fixes **`r` at depth 2 on even times**. It says nothing about
depth 3, and nothing about `010` at unbounded depth.

## 4. Does the rigidity force recurrence? — investigated, NOT settled

The question that decides the proof strategy: does `alt_even` alone force unbounded `010` in
`r(k) = recon d k 1`, for **any** `x`? If yes, the short proof is worth hunting; if no, the argument
must use `u empty` specifically.

| experiment | result |
|---|---|
| 12 random `x`, horizon 400 | **12/12** have `010`; 648 occurrences; first at `K` ∈ {0,1,3,4,6,8,12} |
| `x ≡ 0` (`d = 1,0,1,0,…`) | `r = 0,1,0,1,…` → `010` at **every odd `K`** (199/397) |
| `x ≡ 1` (`d = 1,1,1,1,…`) | `r = 1,0,1,0,…` → 199 occurrences |
| greedy adversarial, `n = 60` | could **not** kill `010`; best was `x ≡ 0`, 58 occurrences, last at `K=114` |
| exhaustive, `n ≤ 14` | **338 of 16,384** `x` at `n=14` have **zero** `010` in depths 1–26 |

**Reading.** The exhaustive result is decisive against a naive hope: finite-prefix avoidance of `010`
**is achievable**, and in a non-negligible fraction of sequences. So `alt_even` alone does **not**
force `010` in every prefix, and a proof of unbounded occurrence cannot rest on the rigidity alone —
it needs either the actual `x = !u empty` or an argument that prefix avoidance is eventually
impossible.

The greedy row is weak evidence the other way and is recorded as such: a greedy adversary minimising
total `010` failed, but greedy cannot look ahead. **No conclusion either way.** The exhaustive search
is a finite certificate about depths ≤ 26, not a statement about unbounded depth.

Also recorded because it bounds any claim: for random `x`, `r` showed **no window-31 repeat in 400
terms** in 4/4 trials — a finite-prefix observation, not a non-periodicity proof.

## 5. Ledger

| # | statement | type | status |
|---|---|---|---|
| R1 | `survivorDriver (2*s) = true` | **proved** (from `alt_even` + `Psi_col`) | ✅ compiled |
| R2 | `recon d 2 t = xor (d (t+1)) (d t)` | **proved** (definitional) | ✅ compiled, 0 axioms |
| R3 | `d (2s) = true → recon d 2 (2s) = !(d (2s+1))` | **proved** | ✅ compiled, 0 axioms |
| R4 | `RecurrenceObligation` | **definition** — frozen target | ✅ compiled |
| R5 | `RecurrenceObligation → CQ01Empty` | **proved** (V3 interface) | ✅ compiled |
| **R6** | **`RecurrenceObligation` itself** | **open conjecture** | ❌ nothing proves it |
| R7 | `alt_even` alone ⟹ unbounded `010` in `r` | **open**, counter-evidence | ⬜ 338/16,384 `x` at `n=14` avoid `010` on depths ≤ 26 |
| R8 | `¬∃ W, ∀ K≥W, ¬Occurs010 d K` (V5 shape) | **open** | equivalent to R6 constructively-plus-EM |

No axiom, no `sorry` counted as a proof. R6 and R7 are not assumed anywhere.

## 6. Where the argument must go

R1 gives the driver a rigid skeleton (`true` at every even index). R3 pins `r` at **depth 2**. Neither
reaches depths `K+1, K+2, K+3` at arbitrary `K`, which is what `010` needs.

The gap between R3 and R6 is the whole problem, and it is now located precisely: **the rigidity
constrains depth 2 only; the target needs three consecutive depths at unbounded offset.** Progress
must either

- iterate R2/R3 to a closed form for `recon d k t` at general `k`, or
- show that `x = !u empty` specifically cannot avoid `010` — which is where `u empty`'s own structure,
  rather than `alt_even`, has to enter.

The §4 exhaustive result says the second is necessary: `alt_even` alone admits prefix-avoiding `x`.

## 8. Correction to §4 — the finite experiment showed a DELAY, not insufficiency

The reviewer is right and §4 overstated. What the earlier exhaustive run established is:

> Some choices of the first 14 free bits produce no `010` within the tested depth interval.

It did **not** establish:

> Some infinite choice of free bits eventually avoids `010`.

Those finite prefixes could all be forced to produce an occurrence later. The withdrawn sentences
were "a proof cannot rest on the driver's rigidity" and "§4 says `x = !u empty` is necessary".

**Corrected R7:** rigidity alone does not force an occurrence **within the tested horizon**. Whether
it forces unbounded recurrence remains open. A rigidity-only proof could still show that every
admissible infinite boundary eventually exits the avoiding language.

## 9. Parity error in the constant-`x` examples — fixed

| `x` | `r` (from `k=0`) | `Occurs010` holds at |
|---|---|---|
| `x ≡ 0` | `0,0,1,0,1,0,…` | **even** `K`, including `K = 0` |
| `x ≡ 1` | `0,1,0,1,0,1,…` | **odd** `K` |

§4 said `x ≡ 0` gives odd `K`. That was wrong. Verified by hand: `r(1) = x₀`, `r(2) = ¬x₀`,
`r(3) = x₁`, so at `K = 0` the pattern is `(x₀, ¬x₀, x₁)`, which is `010` exactly when
`x₀ = x₁ = 0`.

## 10. The prefix-closed avoidance tree — the experiment that was actually needed

For fixed cutoff `W`:

```
T_W = { prefix p of length n : the DETERMINED cells of p contain no Occurs010
        at any offset K with W ≤ K ≤ 2n-4 }
```

Determinacy: `r(k)` reads `d` at times `1..k`; odd times `1,3,…,2s+1` need `x₀..x_s`. So `n` free
bits determine `r(k)` for `k ≤ 2n-1`, and `Occurs010 K` is checkable iff `K ≤ 2n-4`.

Prefix-closed (a prefix has a subset of the determined cells) and finitely branching (2 children).
By König: `T_W` infinite ⇒ an infinite boundary avoiding `010` at every offset `≥ W`;
`T_W` finite ⇒ every infinite boundary produces an occurrence at some offset `≥ W`.

### Result: the tree does not die, and it grows

```
W = 0 :  n=10: 49    n=13: 186    n=16: 696    n=18: 1650   n=20: 3804
W = 3 :  n=10: 103   n=13: 378    n=16: 1387   n=18: 3300   n=20: 7589
```

Growth is ≈ 1.5× per added free bit, sustained from `n = 13` to `n = 20`. No death at any `W` in
`0..6` up to the cap.

**What this establishes:** prefix avoidance is not a rare fluke — it is **abundant**, and the
survivor count grows rather than decays over 20 free bits. That is far stronger than the earlier
"338 of 16 384" framing and it is the correct statement of what the experiment shows.

**What it does not establish:** that `T_0` is infinite. Growth to a depth cap is not a proof of an
infinite branch. The two useful outcomes the reviewer named are exactly:

1. **a proof that `T_W` is finite** → every infinite boundary produces an occurrence beyond `W`, and
   the rigidity-only recurrence claim would be true; **not found**;
2. **an explicit infinite avoiding boundary, or a certified infinite path** → the rigidity-only claim
   is refuted; **not found** — the search reached depth 20 only.

Even a certified infinite branch would concern the **rigidity-only class**, not the actual survivor:
it would say that `alt_even` is insufficient as a proof principle, not that `x = !u empty` avoids
`010`.

**Status of R7:** open. No barrier theorem is claimed.

## 12. Normalized fractions, descendant counts, and one correction to my own framing

Correction first. I wrote that the tree growth "points toward rigidity being a genuine dead end".
That is a research intuition, not a mathematical conclusion, and it is withdrawn. The accurate
statement is §10's: **finite-prefix avoidance is plentiful in absolute count**; nothing about
infinitude or extinction follows.

### 12.1 Normalized fractions

The full binary tree also grows by 2× per bit, so survivor *counts* are uninformative on their own.
`survival_fractions.py`, `T_0`:

| n | `\|T_0(n)\|` | `2^n` | fraction | per-bit growth |
|---:|---:|---:|---:|---:|
| 10 | 49 | 1,024 | 4.7852 % | 1.400 |
| 13 | 186 | 8,192 | 2.2705 % | 1.590 |
| 16 | 696 | 65,536 | 1.0620 % | 1.513 |
| 18 | 1,650 | 262,144 | 0.6294 % | 1.549 |
| 20 | 3,804 | 1,048,576 | 0.3628 % | 1.525 |

These reproduce the reviewer's independently computed figures to four decimal places. Counts grow
≈1.525×/bit while the tree grows 2×/bit, so the fraction falls steadily. **Neither trend settles
infinitude:** increasing counts do not give an infinite branch, and a vanishing fraction does not
give extinction — an infinite set of paths can occupy a vanishing share of prefixes.

### 12.2 Backward descendant counts `E(n,m)`

`E(n,m) = #{p ∈ T_0(n) : p has an extension in T_0(m)}`, computed as `|{q[:n] : q ∈ T_0(m)}|`.

| n \ m | 13 | 16 | 18 | 20 |
|---:|---:|---:|---:|---:|
| 8 | 21 | 21 | 21 | 21 |
| 10 | 42 | 42 | 42 | 42 |
| 13 | 186 | **169** | **169** | **169** |
| 16 | – | 696 | 608 | **608** |
| 18 | – | – | 1,650 | 1,429 |

Two facts stand out, and both are facts about the computed tree only:

1. **Attrition is front-loaded.** `E(13,16) = E(13,18) = E(13,20) = 169`; `E(16,18) = E(16,20) = 608`.
   No level-13 prefix that survived to level 16 died before level 20, and the same holds for level 16.
   All the killing happens early (186 → 169 by level 16; 23 → 21 by level 13).
2. **Surviving prefixes branch fairly evenly.** 169 level-13 prefixes carry the 3,804 level-20
   descendants (mean ≈ 22.5, maximum 54 from a single prefix). So this is *not* the "most old
   prefixes die, a small subset supplies everything" shape — 90.9 % of level-13 prefixes persist.

The front-loaded pattern is the first signal that a **state-family extension rule** (the reviewer's
second certificate type) might exist: surviving prefixes appear to reach a regime after which they
keep extending. It is a signal, not a certificate — `E(n,m)` stabilising between two finite `m` does
not show it stabilises for all `m`.

### 12.3 Nesting — the earlier `W` table was not six confirmations

`T_0 ⊆ T_1 ⊆ T_2 ⊆ …`, because avoiding every offset avoids the offsets beyond any later cutoff.
Nonemptiness of `T_0` at a level therefore already implies nonemptiness of `T_W` at that level. The
`W = 0..6` numbers in §10 measure **how much freedom initial exceptions add**; they are not
independent survival evidence. Read as one fact plus a freedom measurement from here on.

Note the logical asymmetry the reviewer named: a certified infinite path in **any one fixed** `T_W`
refutes the universal rigidity-only claim, whereas proving the universal claim by this route requires
**every** fixed `T_W` to have no infinite path — not merely `T_0`.

### 12.4 Status

R7 stays **open**. Not promoted:

- finite growth → not infinitude;
- survival to `n = 20` → not permanent extendibility;
- a repeating visible suffix → not a certificate, because the reconstruction can retain information
  outside the visible suffix (`EC-READOUT-NOT-LEVER` applies to *any* compressed state, including a
  proposed free-bit period, unless the extension rule is proved).

Candidate certificates, in the order I would try them:

1. **an explicit recursively specified `x`** (periodic or morphic) with a proof that its reconstructed
   row avoids `010` — testable now by writing down candidates from the persistent level-13 set;
2. **a state-family extension rule** — the front-loaded attrition in §12.2 is the reason to look;
3. **a well-founded measure on surviving prefixes** proving `T_W` terminates.

### 13. Extension-rule search: uniform blocks refuted, and the repo already has the certificate format

### 13.1 The 169-prefix set is literally identical across horizons

Not just equal in count — verified as sets:

```
|S13| = 186   |anc(16)| = 169   |anc(18)| = 169   |anc(20)| = 169
anc(16) == anc(18) : True
anc(18) == anc(20) : True
anc(20) subset of S13 : True
```

So the plateau means the **same 169 prefixes**, exactly as the reviewer predicted from nesting.

### 13.2 Full descendant distribution (replaces "branching is even")

```
total descendants: 3804 (= |T_0(20)|)
prefixes contributing 0: 0
min 1   median 21   mean 22.51   max 54
histogram: 1->3, 2->1, 3->1, 4->2, 7->3, 8->4, 9->3, 10->7, 11->5, 12->5, 13->9, 14->10, ...
tail: 47->2, 50->1, 52->2, 54->1
```

The distribution is **broad**, not even: contributions range from 1 to 54 with a long tail. The
earlier "branching is even" claim rested on mean and max alone and is withdrawn — mean ≈ median ≈ 21
describes the centre, but the spread is the more informative fact.

### 13.3 No uniform extension block works

Checked every block `b` with `|b| ≤ 3` against **all 169** persistent prefixes:

| `b` | survives | first failing prefix |
|---|---|---|
| `0` | 154/169 | `0100000011110` |
| `1` | 143/169 | `0100001010000` |
| `01` | 128/169 | `0100000011100` |
| `00` | 117/169 | `0100000010110` |
| `10` | 110/169 | `0100000010110` |
| `11` | 105/169 | `0100000010110` |
| `011` | 100/169 | `0100000011100` |
| `000`,`100`,`110`,`001`,`101`,`111` | 77–85/169 | `0100000010110` |

**Blocks that work for every persistent prefix: NONE.**

So certificate type (2) is **refuted at uniform granularity `|e| ≤ 3`**: there is no fixed block
appended uniformly to the whole persistent set. What remains open is a rule whose block **depends on
the state** (`e(p)`), or a recursive/morphic rule — exactly as the reviewer allowed ("the extension
block may depend on the state; it need not be periodic or bounded in length").

First failing prefixes are recorded above as the reviewer asked: they are the more informative
artifact than another aggregate count.

### 13.4 The repository already ships the certificate format — this is the actionable find

The "4 zero" notes are real and are cycle certificates:

```
lean/Ruliology/CellularAutomata/Rule30Certificates/ZeroBoundaryStripeCycles0..3.lean
```

`ZeroBoundaryStripeCycles0.lean` alone proves six kernel-checked front-window cycles:

```lean
def Cycle (K S W0 p0 lam : Nat) : Prop := ...

theorem seg_0_1_0 : seg 32 31 0 0 1 4096 0 0 1 = true := by decide +kernel
theorem cyc_0_1 : Cycle 32 31 0 1 4096 :=
  ⟨by decide, by decide, (seg_sound 32 31 0 0 1 4096 0 0 1 seg_0_1_0)⟩
-- cyc_1_0, cyc_6_1 (length 4096); cyc_2_1, cyc_3_0, cyc_7_0 (length 16384)
```

and `Rule30ZeroBoundaryStripeFamily.lean` consumes them to prove a **family death theorem** of
exactly the shape this task keeps asking for:

```lean
theorem stripe_prefix_family (m : Nat) (b0 b1 b2 : Bool) :
    ∃ d, 1 ≤ d ∧ d ≤ m + 5 ∧ (∀ k, 1 ≤ k → k < d → row3 m b0 b1 b2 k = stripe k) ∧
      row3 m b0 b1 b2 d ≠ stripe d ∧
      ∃ t, t ≤ d - 1 + 31 ∧ t % 2 = 0 ∧ zrow (row3 m b0 b1 b2) t 1 = false
```

**This is certificate type (1) already implemented**: an explicit cycle model, `decide +kernel`
segment checks (`seg … = true`), `seg_sound` to lift a segment into a `Cycle`, `path_append` to
concatenate, and a per-class orbit chosen by `cases` on `(m mod 2, v)`.

**The consequence for the handoff.** The next step is not to invent a certificate format for
`T_W` — it is to reuse `Cycle` / `seg` / `seg_sound` on the free-bit ring. A periodic candidate
`x` becomes a finite ring state; if the induced reconstruction state returns to itself after `lam`
steps, `seg` certifies it in the kernel, and the cycle gives avoidance at all depths. That is a
concrete, already-supported path, and it also settles the "periodic candidate is not an invalid
compression" point: the ring model is legitimate precisely because the cycle is an *exact* state
identity, not a readout resemblance.

**Caveat, stated so it is not over-read:** the existing certificates cover the stripe-prefix family
(`S[1..m] · v · 0^∞`, `|v| ≤ 3`) and conclude about **depth 1 at even times**, not about `010` at
unbounded **depth** on the `T_W` free bits. Reusing the format requires building the matching `seg`
state for our question. The format transfers; the certificate does not.

### 13.5 Boundaries kept

- A periodic `x` is a legitimate candidate boundary; only the avoidance proof is owed (§13.4 gives
  the mechanism).
- The forest stays an instrument. The AND/NAND and depth/time distinctions are fixed by source
  definitions and recurrence equations — the forest's signature does not certify them.
- R7 remains **open**; nothing in §13 promotes a finite observation to a certificate.

Progression, unchanged:

```
finite descendant persistence -> candidate extension rule -> proved invariant and closure
```

`grok_400_trees.py` was the instrument that made the coordinates legible: it established that
`aAnd`/`aNand` are different objects, that the driver sits at depth 1 while the target sits at time 1,
and that 99 of 100 positions are live. It is not a proof source and it is not re-run here. It stays in
the toolset as a **grounding instrument** for exactly the case described — when a wall is hit or a
proof needs to be explainable before it is implemented, the forest is the fastest way to render the
current position concretely. Recorded so it is not mistaken for abandoned work.

Bounded task: extend `T_W` deeper and look for either a self-similar structure (which would allow an
explicit infinite branch to be *written down* and verified symbolically) or a rank function on
surviving prefixes (which would prove termination). Both are concrete; neither is a survey of more
random samples.

The forcing-composition question is **not** reopened: `cq01Empty_of_recurrence` carries `hforces`
because `Local010Forcing` is out of import scope, and `ConnectionLinks_Composed.lean` already
discharges it. That is interface organisation, not a mathematical gap.

The next discovery feeds `RecurrenceObligation` directly. No further wrapper is needed.

`RecurrenceTarget.lean` (R1–R5, compiled, axiom output at end of file),
`driver_structure.py` (rigidity + random/structured `x` census),
`adversarial_x.py` (exhaustive `n ≤ 14` and greedy search).

```
cd scratch/placeholder_theoretical_branches_20261101_v1
lake env lean ../recurrence_target_20261105_v1/RecurrenceTarget.lean     # EXIT=0
```
### 13.6 The forest, kept in view (restored heading)

`grok_400_trees.py` was the instrument that made the coordinates legible: `aAnd` vs `aNand` as
different objects, driver-at-depth-1 vs target-at-time-1, 99 of 100 positions live. It is not a
proof source and is not re-run here. It stays in the toolset as a grounding instrument for the case
described -- when a wall is hit, or a proof needs to be explainable before it is implemented. The
AND/NAND and depth/time distinctions are certified by source definitions and recurrence equations,
not by anything the forest renders.

## 14. The first unconditional dynamical facts about the survivor driver

All compiled in `RecurrenceTarget.lean`, all `[propext, Quot.sound]`, no `sorryAx`:

```lean
theorem survivorDriver_odd (s) : survivorDriver (2*s+1) = !(u empty s)
theorem survivorDriver_no_two_false (t) :
    ¬ (survivorDriver t = false ∧ survivorDriver (t+1) = false)
theorem survivorDriver_or (t) : (survivorDriver t || survivorDriver (t+1)) = true
theorem recon_two_false_iff (t) :
    recon survivorDriver 2 t = false ↔ (survivorDriver t = true ∧ survivorDriver (t+1) = true)
theorem recon_two_true_iff (t) :
    recon survivorDriver 2 t = true ↔ ¬ (survivorDriver t = true ∧ survivorDriver (t+1) = true)
```

`no_two_false` is unconditional in the sense the toolkit lacked: no `hcenter`, no periodicity,
no hypothesis on the right half. It follows from `alt_even` via `survivorDriver_self_even` — one
of any adjacent pair is even, and even is always black.

### Does it feed the machine? Partly, and not to completion — stated plainly

`recon_two_false_iff` / `recon_two_true_iff` are the **feed**: they convert the driver fact into an
exact statement about `recon` at depth 2, which is the form the recurrence consumes.

But they are **not sufficient**, and the reason is already measured:

- `no_two_false` is implied by `d(2s) = true`, and `d(2s) = true` **is the definition of the `T_W`
  class** used in §10–§13. That class grows at ≈1.5×/bit to `n = 20` with no death and no uniform
  extension block of length ≤ 3.
- So the unconditional facts now in the toolkit are strictly inside a class already shown not to force
  `010` within tested horizons.
- The target needs three consecutive depths `K+1, K+2, K+3`; the new levers act at **depth 2 only**.

**Verdict: new unconditional lemmas, real and compiled; R6/R7 unchanged.** This adds tools, not
distance.

### Where the next unconditional fact must come from

Exactly one place is left unexplored. The driver is

```
d(2s)   = true            -- proved, unconditional
d(2s+1) = !(u empty s)    -- proved
```

so the only remaining degree of freedom is `u empty`, i.e. `drv altCol empty (2s+1) 1` — column 1 at odd
steps of the alternating-driven evolution from the empty right half. **No unconditional fact about
`u empty` exists in this repository.** That object, not the pool combinatorics, is the next bleed.

## 16. The target reformulated as a single column, with exact depth dependence

Key observation. `Occurs010` at `K` reads depths `K+1, K+2, K+3` at **time 1**, and `1 = 2*0 + 1`.
So the entire target lives in the **odd-time column at `s = 0`**:

```
F s k := recon d k (2s+1)        d(2j) = true, d(2j+1) = !(v j)

RecurrenceObligation  <=>  for every W there is K >= W with
                           (F 0 (K+1), F 0 (K+2), F 0 (K+3)) = (false, true, false)
```

### Exact depth dependence (`column_form.py`, N = 12 v-bits, all 2^12 assignments)

| depth `k` | depends on | ones / 4096 |
|---|---|---|
| 0 | — | 0 (constant) |
| 1 | `v0` | 2048 |
| 2 | `v0` | 2048 |
| 3 | `v1` | 2048 |
| 4 | `v0,v1` | 1024 |
| 5 | `v0..v2` | 2048 |
| 6 | `v0..v2` | 2560 |
| 7 | `v0..v3` | 2048 |
| 8 | `v0..v3` | 1280 |
| 9 | `v0..v4` | 2048 |
| 10 | `v0..v4` | 2432 |
| 11..22 | one new `v` per two depths | odd `k`: 2048 |

Two structural facts, both new here:

1. **Footprint.** `F 0 k` depends on exactly `v 0 .. v (k/2)` — for odd `k` through `k/2`, for even
   `k` through `k/2 - 1`. So **depth `k` reads exactly the first `floor(k/2)` bits of `v`**, no more
   and no fewer. Depth is a *growing window anchored at the left*, not a sliding window — which is why
   periodic structure in `v` does not immediately give periodic structure in `k`.
2. **Odd depths are exactly balanced.** For every odd `k` in range, `F 0 k` is `true` on exactly 2048
   of 4096 assignments. Even depths are unbalanced (1024, 2560, 1280, 2432, 1600, 2464, 1872, 1896,
   1820, 2094).

### Depths 1–4 table cross-verified against the enumeration

```
k=1 matches !(v0)     on all 4096 assignments: True
k=2 matches v0        on all 4096 assignments: True
k=3 matches !(v1)     on all 4096 assignments: True
k=4 matches v0 && v1  on all 4096 assignments: True
```

So the compiled Lean table of §15 and this independent enumeration agree.

### What this changes

The target is no longer about pool combinatorics, strips, or free-bit trees. It is:

> the odd-time column `F 0` at `s = 0` contains `0,1,0` at unbounded depth, where depth `k` is a
> Boolean function of `v 0 .. v (k/2)`, and `v = u empty` is the only constrained object.

The only unconditional information about `v` is the upstream gap law (after 146, a black is followed
by the next black at distance 3 or 5). **Nothing in this repository constrains `v`**, and the kit
containing `Rule30GateTrap` is not a dependency.

### The honest blocker

The footprint theorem cuts both ways. Because depth `k` reads the first `floor(k/2)` bits of `v`, the
target quantifies over Boolean functions of growing arity. Consequently:

- a finitely-branching-tree argument (König) cannot apply directly — the "state" is an unbounded
  prefix, not a finite one;
- a periodicity argument does not apply — the dependence is on a *prefix*, not a *window*.

What would bridge it is a **renormalisation**: a rule relating `F 0 (k+2)` to `F 0 k` plus one new
`v` bit. The upstream warning `u_empty_transform_not_spaced` says the existing spacing translation is
not such a rule, so a renormalisation would have to be found rather than inherited. That, not another
probe, is the next real target.


**Withdrawn:** "no unconditional fact about `u empty` exists anywhere in this repository." The scope
was the checked local revision, but the summary table read as "anywhere", which is the error this
project keeps catching in other people.

Verified locally: `Rule30GateTrap.lean` is **absent** from this tree and the WolframInstitute kit is
**not** a `lakefile.toml` dependency (only `lean` and `equivalents` are, plus Mathlib and toolchain
packages in `.lake/packages`). So the absence is real but it is an absence from *this* revision.

Upstream reports, for exactly this object and unconditionally: `entry_empty` (trap entry at t = 293),
`u_empty_146`, `u_empty_gaps` (after 146, every black followed at distance 3 or 5),
`u_empty_black_within`, `u_empty_window`, `u_empty_spaced`, and `u_empty_transform_not_spaced`.
Not locally compilable here; not re-verified by me.

### The identity table, compiled

With `v s := u empty s`, `d := survivorDriver`, `d(2s) = true`, `d(2s+1) = !(v s)`:

| depth | plain  | odd   |
|---|---|---|
| 2 | `recon_2_even (s) : recon d 2 (2s)   = v s` | `recon_2_odd (s) : recon d 2 (2s+1) = v s` |
| 3 | `recon_3_even (s) : recon d 3 (2s)   = !(v s)` | `recon_3_odd (s) : recon d 3 (2s+1) = !(v (s+1))` |
| 4 | — | `recon_4_odd (s) : recon d 4 (2s+1) = (v s && v (s+1))` |

All six `[propext, Quot.sound]`, EXIT=0, no `sorryAx`. These match the table supplied by the
reviewer exactly; I also checked each by hand from `R_{k+2}(t) = xor (R_{k+1}(t+1)) (R_{k+1}(t) || R_k(t))`.

### The transfer, compiled as an interface

```lean
theorem recon_4_odd_false_of_gaps
    (hgap : ∀ s, 146 ≤ s → u empty s = true → u empty (s + 1) = false) :
    ∀ s, 146 ≤ s → recon survivorDriver 4 (2 * s + 1) = false
```

`[propext, Quot.sound]`, no `sorryAx`. The hypothesis is exactly the shape `u_empty_gaps` supplies.
Routed as a hypothesis rather than restated, because the module is not in scope here.

### What this does and does not do

- **Does:** transfers an unconditional temporal property of the real driven right half into an exact
  reconstruction statement. This is strictly beyond the even-index skeleton, because that skeleton is
  shared by every arbitrary boundary `x` in the `T_W` class, whereas `u_empty_gaps` is specific to
  `u empty`.
- **Does not:** prove recurrence. Depth 4 is a **fixed** depth; the target varies depth at fixed
time 1 (`K+1, K+2, K+3`).
- **Does not automatically iterate.** The reviewer's own warning stands: the upstream file proves
  `u_empty_transform_not_spaced`, so the spacing translation cannot simply be applied twice. Any
  iteration argument must confront that.

### Next bounded task

1. Pin a kit revision containing `Rule30GateTrap`.
2. Replace the `hgap` hypothesis with `u_empty_gaps`.
3. Check whether the resulting even/odd depth-4 form matches the assumptions of the spacing-
   renormalisation machinery, given `u_empty_transform_not_spaced`.
