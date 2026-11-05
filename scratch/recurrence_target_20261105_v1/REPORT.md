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

## 11. What the next handoff should be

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