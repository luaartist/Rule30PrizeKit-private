# Four corrections from the local-010 audit, and the bridge it unblocked

Accepted in full. One of them is a repeat of a habit I have already been caught on twice tonight.

---

## 1. The local forcing fact: proved, and bridged to `recon`

New file: `scratch/sideways_reset_words_20261104_v1/Local010Forcing.lean`.
`lake env lean` → **0 errors, 0 sorryAx.**

| declaration | axioms |
|---|---|
| `xor_xor_cancel` | **0 axioms** |
| `local_010_forces_last` | **0 axioms** |
| `local_010_windows` (the 4 of 32) | `[propext]` |
| `local_010_windows_all_black` | `[propext]` |
| `recon_row1_eq`, `recon_row1_eq'`, `recon_row1_eq''` | **0 axioms** |
| **`recon_row1_010_forces`** | **0 axioms** |

### The index correspondence, derived not assumed

`recon_two` at `t = 0` gives `r(k+2,0) = r(k+1,1) ⊕ (r(k+1,0) ∨ r(k,0))`, so solving for row 1:

```
recon a (K+1) 1 = C ⊕ (B ∨ A)
recon a (K+2) 1 = D ⊕ (C ∨ B)
recon a (K+3) 1 = E ⊕ (D ∨ C)
```

with `A,B,C,D,E = recon a (K..K+4) 0` — exactly the `c⊕(b∨a)`, `d⊕(c∨b)`, `e⊕(d∨c)` of the audit.
Note the row-1 indices are `K+1, K+2, K+3`, not `K, K+1, K+2`; the three proved `recon_row1_eq*`
lemmas pin that down.

### The bridge theorem

```lean
theorem recon_row1_010_forces (a : Nat → Bool) (K : Nat)
    (h0 : recon a (K + 1) 1 = false)
    (h1 : recon a (K + 2) 1 = true)
    (h2 : recon a (K + 3) 1 = false) :
    recon a (K + 4) 0 = true        -- 0 axioms
```

So the local calculation is now integrated, not merely proposed. It holds for **every** `K` and
**every** driver `a` — no finiteness, no `K₀`, no cone hypothesis.

### Two counting facts, kernel-checked

`local_010_windows` reproduces the CSV enumeration from inside Lean:
`[[0,0,0,1,1], [0,1,1,0,1], [1,0,1,0,1], [1,1,1,0,1]]` out of 32 — the four windows
`00011`, `01101`, `10101`, `11101`. `local_010_windows_all_black` confirms the `e = true` column.

**What this does not do:** it is one implication at one depth. It says nothing about whether row-1
`010` occurs unboundedly in `recOn (boundary emptyGate)` — which is the audit's own point and the
real gap.

---

## 2. "Long dependence ≠ no finite-state proof" — my headline was too strong

Accepted. My report said the growing reconstruction state rules out a finite-state argument. It
does not. The distinction:

- **bounded lookback** — retain the last `m` input bits. Long-range sensitivity *does* challenge this.
- **finite-state summary** — retain one of finitely many summaries of the whole prefix. Not challenged
  by long sensitivity, and not excluded by any measurement I ran.

To exclude the second you need an **unbounded family of pairwise distinguishable prefixes**, and even
that excludes only *that transducer representation*, not every finite-state invariant that could
prove infinite support.

The defensible headline, and I adopt it:

> No bounded-state reduction was established. The measured sensitivity and growing
> distinguishability challenge the natural fixed-window approaches.

That is a statement about what I measured. "Wall" was a word I did not earn — and this is the third
time tonight I have promoted a measurement to a barrier.

## 3. The avoidance trees — the correct reformulation, with its claims demoted

The useful structural object is the finitely branching avoidance tree `T(D₀)`, and the gap-language
claim is `∀ D₀, T(D₀)` finite. That formulation **keeps** the growing state instead of assuming it can
be compressed — which is precisely why it survives correction 2.

Two things in my write-up must be hypotheses, not conclusions:

- "both trees are subcritical" — **hypothesis**;
- "branching cannot outrun the density of `010`s" — **hypothesis**.

Converting either into a proof needs a bound that controls **surviving branches uniformly**, not the
observed density along completed runs. A well-founded rank on avoidance prefixes, or a proved
contraction across defined levels, would supply it. Neither exists.

## 4. Two further corrections

**(a) "No counterexample is possible in principle because `emptyGate` is one fixed sequence."**
Accepted — that reasoning is invalid. For a fixed sequence the negation of the bridge is a perfectly
well-formed proposition:

```
∃ W, ∀ K ≥ W,  row 1 has no `010` starting at K+1
```

My finite occurrence counts do not decide it. And even if it held, it would refute only this
sufficient mechanism, not `CQ01Empty` — other patterns could still force unbounded black cells.

**(b) "Healed" means no *observed* damage.**
Accepted. A perturbation classified as healed because its last disagreement lies well before the
horizon has not been shown to agree forever. The `H/t₀ ≈ 6.5` relation must be stated in terms of
**last observed disagreement** unless a synchronisation certificate proves permanent agreement. No
such certificate exists here.

---

## Process note

Correction 1's meta-remark — *"I should not previously have described the named Lean lemmas as
established without locating and checking them"* — is the same failure I logged twice tonight
(`left_of_black` re-derived; `permutive_aux` not `#check`ed). Three occurrences now make it a
pattern, and the rule already written into the bench stands: **`#check` before claiming.**

This turn I applied it in the other direction: rather than assert the `recon` correspondence, I
derived it from `recon_two` and split it into three separately-proved lemmas so the indices are
machine-checked rather than argued.

## Status

| item | status |
|---|---|
| local `010` forcing | **proved**, `0 axioms` |
| `recon` bridge at every `K` | **proved**, `0 axioms` |
| 4-of-32 window enumeration | **proved**, `[propext]`, matches the CSV |
| unbounded row-1 `010` for `emptyGate` | **open** |
| universal finite-state impossibility | **not established**; headline withdrawn |
| avoidance-tree finiteness | **formulation**, not result |
| survivor | still the object to understand |

Scratch only. Not in any lakefile, not imported by the module. Nothing committed.