# Scaled selectability: the missing link to the reconstruction

Probe: `scaled_selectability.py`. Two lemmas stated in the **original `recon` convention**, verified
exhaustively. Neither is yet a Lean theorem — that is the next deliverable.

## 0. The conventions, fixed explicitly

Real definition, `lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean:507`:

```lean
def recon (a : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | 1, t => a t
  | k + 2, t => xor (recon a (k + 1) (t + 1)) (recon a (k + 1) t || recon a k t)
```

```lean
def boundaryOfFree (x : Nat → Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then true else x (t / 2)
```

**The `recon` convention is the one my probes already use.** Measured: `go(k,t) = recon
(boundaryOfFree x) k t`, **0 mismatches over 4992 checks**.

So my earlier "`a = ¬x`" finding in `recon_align.py` was not a contradiction — it was an artefact of
comparing against **`reconLeft`**, whose base case is different:

| | depth 0 | depth 1 |
|---|---|---|
| `recon` | `false` | `a t` |
| `reconLeft` | `decide (r % 2 = 0)` | `!(a (r/2))` for odd `r` |

Two different functions, two different (but compatible) alignments. `recon` is the right object to
work with, because it is what `RecurrenceObligation` is phrased against.

## 1. The two scaled lemmas

Hypothesis `H n x y` : `∀ i, i < n → x i = y i`.

**L1 — earlier outputs preserved.**
```
H n x y  →  ∀ k, k ≤ 2*n  →  recon (boundaryOfFree x) k 1 = recon (boundaryOfFree y) k 1
```

**L2 — the newest bit changes the odd-depth output by exactly that bit.**
```
H n x y  →  recon (boundaryOfFree x) (2*n+1) 1  ⊕  recon (boundaryOfFree y) (2*n+1) 1
           =  x n  ⊕  y n
```

Indices are separate on purpose: full boundary time `2n+1`, free-bit index `n`, reconstruction depth
`2n+1`, reconstruction time `1`. No subtraction on `Nat`, no `(r-1)/2-1`-style phrasing.

## 2. Verification (exhaustive, not sampled)

| n | L1 failures (`k = 0..2n`) | L2 failures |
|---|---|---|
| 0 | 0 | 0 |
| 1 | 0 | 0 |
| 2 | 0 | 0 |
| 3 | 0 | 0 |
| 4 | 0 | 0 |
| 5 | 0 | 0 |
| 6 | 0 | 0 |

Free-bit footprint: `recon (boundaryOfFree x) k 1` reads exactly `x 0 … x ⌊(k-1)/2⌋` — the
`⌊(k-1)/2⌋ = n` case being `k = 2n+1`. Even `k` introduces no new free bit, since `d` fixes even
positions to `true` — which is why L2 is stated at odd depth only.

## 3. Selection, as a construction

Provisional `x n = 0` gives `D₀ = recon (boundaryOfFree x) (2n+1) 1`. For a desired `D*`, set
`x n = D₀ ⊕ D*`. Then L1 keeps every output through depth `2n`, and L2 makes depth `2n+1` equal `D*`.

Measured for `n = 1..5`, every `x` prefix and both values of `D*`: the selection realises `D*` **and**
preserves every depth `≤ 2n`. So `D* = (¬B) ∧ C` feeds the compiled Boolean lemma
(`FrontierSelection.choose_output_avoids_two_windows`) directly.

## 4. Status

| step | status |
|---|---|
| Boolean safety rule `D = (¬B) ∧ C` protects `BCD`, `CDE` | **compiled** (Lean 4.35.0) |
| `go = recon ∘ boundaryOfFree` | **measured, 0/4992** |
| L1 (earlier outputs preserved) | **measured, n ≤ 6** — Lean proof open |
| L2 (newest bit = output change) | **measured, n ≤ 6** — Lean proof open |
| selection realises `D*` and preserves the prefix | **measured, n ≤ 5** |
| `reconLeft` alignment (separate obligation) | **measured, a = ¬x, k ≥ 1** — Lean proof open |
| extension theorem / infinite path | **open** |
| refuting universal rigidity-only recurrence | **open** |

## 5. Proof route for L1/L2

Both follow from one induction. Let `P(k)` be: for all `t`, if `a`, `b` agree on `[t, t+k-2]` then

```
recon a k t ⊕ a (t+k-1)  =  recon b k t ⊕ b (t+k-1)          (k ≥ 1)
```

- `k = 1`: both sides are `a t ⊕ a t = false`.
- Step uses `P(k+1)` at `t` and at `t+1`, plus `P(k)` at `t`, with agreement on `[t, t+k]`. The two
  `OR` inputs are equal across `a` and `b` because agreement on `[t, t+k]` makes the `⊕` equalities
  collapse to plain equalities.

Then L2 is `P(2n+1)` at `t = 1` with `a = boundaryOfFree x`, `b = boundaryOfFree y`; the agreement
hypothesis `[1, 2n-1]` is discharged by `H n x y` (odd positions carry `x 0..x n-1`, even positions are
`true` on both sides), and `a (2n+1) = x n`. L1 is the plain congruence form obtained from the same
induction without the `⊕ a (t+k-1)` term.

**Two-step induction is required** (the `k+2` case of `recon`), and `Nat` subtraction should be
avoided in the statements — use `k ≤ 2*n` and explicit `2*n+1`, as above.
