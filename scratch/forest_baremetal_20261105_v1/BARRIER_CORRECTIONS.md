# Five corrections to the light-cone barrier — two are my errors

Probe `dcongit.py`. All five accepted; §2 and §3 are outright mistakes in `FRAME_BOUND.md`.

## §1 — The bound is valid, and sharper than I stated

Your proof is the right one and I had the inequality sloppier. Correct form:

> Suppose the inclusive prefix `0 ≤ d ≤ D` is periodic from `T` with period `P > 0`. Put `n = ⌊D/2⌋`.
> If `T + P ≤ n`, apply periodicity at `s = n − P`, coordinate `d = 2n`:
> `D_n(2n) = 1` (right light-cone edge) but `D_{n−P}(2n) = 0` (since `2n > 2(n−P)`).
> Contradiction. Hence **`T + P ≥ ⌊D/2⌋ + 1 > D/2`.**

Two things better than what I wrote:
- **Exact integer statement**, not a strict real inequality.
- **It applies to every certified onset–period pair**, not only the least one. I had implicitly been
  talking about `(T_D, P_D)` as if unique; the bound constrains any `(T, P)` that certifies the window.

## §2 — Two errors of mine

**(a) I conflated the sum with the onset.** The bound is on `T + P`, never on `T` alone. A large period
satisfies it with a small onset, so `T_D ≥ 0.5D` does **not** follow. I wrote that it did.

**(b) The serious one.** I argued "with `c = 0.5`, `T_D + P_D ≥ 0.5D + 1 < D`, so diagonalisation would
still go through." That inference is **invalid**: a lower bound lying below `D` says nothing about where
`T + P` actually sits. `LB < D` does not imply `T + P < D`. I used a bound to constrain a quantity from
the wrong side.

Correct conclusion:

> The light-cone argument alone does **not** establish `T + P > D`. It establishes `T + P > D/2` and
> nothing stronger. It does not show diagonalisation succeeds, and it does not show that no other
> light-cone argument could improve the bound.

## §3 — The two upgrade targets are not equivalent

I wrote "`T_D ≥ (1−o(1))·D`, equivalently `T_D + P_D > D` for all `D`." **The "equivalently" is false.** Your
counterexamples are decisive:

| setting | onset / sum behaviour |
|---|---|
| `D = n²`, `T_D = n²−n`, `P_D = 1` | `T_D/D → 1`, yet `T_D + P_D = n²−n+1 < D` for `n > 1` |
| `T_D = 0`, `P_D = D+1` | strict sum inequality holds, with no near-linear onset at all |

So near-linear onset does **not** give the sum inequality, and the sum inequality does **not** give
near-linear onset. Also, `T_D + P_D > D` is a ratio-above-1 at each `D`, not a uniform slope `1 + ε`.

## §4 — The diagonalisation bridge is a separate theorem, and it is not stated

Fixed-depth temporal periodicity gives

```
D_{t+P}(t) = D_t(t)          same spatial coordinate
```

whereas centre periodicity would need

```
D_{t+P}(t+P) = D_t(t)        spatial coordinate MOVES with t
```

The onset bound constrains the first; the target needs the second. Variable periods `P = P(D)` add a
further compatibility obligation. So **"needed constant 1" is a proposed obstruction for one particular
extraction method, not a consequence of `Problem1`** — which concerns one fixed positive period on the
centre tail. I overstated it as though it followed.

## §5 — The `Δc` identity is exact but asymmetric, and the asymmetry is a law

Verified over 900 rows:

```
V1  Δc = l ^ r ^ (c&r)                     0 violations
V2  swap difference = c & (l^r)            0 violations
V3  c = 0  =>  Δc = l ^ r                  0 violations  (468 cases)
V4  c = 1  =>  Δc = l                      0 violations  (432 cases)
black fraction 0.4800
```

I had called this identity "the only relation that reads the centre symmetrically". **It does not** — the
swapped form differs by `c ∧ (l ⊕ r)`. The conditional structure is the real content:

```
c_{t+1} = ¬x_t(−1)              when c_t = 1
c_{t+1} = x_t(−1) ⊕ x_t(1)      when c_t = 0
```

**When the centre is black, the next centre value is decided by a single neighbour**; when it is white, by
two. That is a piecewise law with the switch on `c_t` itself — a much better object to investigate than
left–right symmetry, exactly as you say.

## What I am doing with the measured ratios

Demoted, per your closing instruction. `(T+P)/D = 1.375, 1.547, 1.398, 1.277, 1.309` at
`D = 32…512` are **motivation**, not an established factor-of-two gap. The bound `T+P ≥ ⌊D/2⌋+1`
holds for all five (44≥17, 99≥33, 179≥65, 327≥129, 670≥257) and so does `T+P > D`, but the second is a
measurement whose consumer theorem does not yet exist.

## The next theorem to state, in your order

1. **Formalise the prefix-periodicity hypothesis** — inclusive prefix `0..D`, period `P > 0`, onset `T`,
   with the endpoint convention fixed.
2. **Formalise the half-window lemma** `T + P ≥ ⌊D/2⌋ + 1`, quantified over every certified pair.
3. **State the diagonal-extraction theorem separately** — what exactly would carry `D_{t+P}(t) = D_t(t)`
   to `D_{t+P}(t+P) = D_t(t)`, and under what hypothesis on `P`. Only then does any inequality become the
   right target.

Until (3) exists, "constant 1" is not the goal; it is one guess at what the goal might be.
