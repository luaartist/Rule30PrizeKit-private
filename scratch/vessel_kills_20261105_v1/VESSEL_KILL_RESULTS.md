# Vessel kill checks — executed

Response to `notes/rule30-lie-vessel-proposal.md` (commit `6f9b994`). Runs its §5 cheap kills and
its §6 trinification experiment.

Date: 2026-11-05. Probes: `Rule30PrizeKit-private/scratch/vessel_kills_20261105_v1/`
(`probe_vessel_kills.py`, `probe_vessel_kills2.py`, pure Python 3).

**No mathematical change to `CQ01Empty`.** This note is about the vessel proposal only. The open
obligation there is unchanged: `Unbounded010` for `aPsi` or for the gate driver.

## Bottom line

The proposal dies at step 4 (`Φ ∘ F = T ∘ Φ`) for a reason that is **not specific to Rule 30, not
specific to E8, and not fixable by choosing a better vessel**:

> Rule 30 has a fixed point. Any non-trivial action of a finite group on the colours therefore
> contradicts equivariance at that point.

Everything below is the detail, plus one genuinely useful negative lemma.

## K2 — point symmetries (confirms the proposal)

Computed over all 8 neighbourhoods:

| transform | resulting rule |
|---|---|
| mirror `(l,c,r) → (r,c,l)` | **Rule 86** |
| complement `x → 1−x` | **Rule 135** |
| both | **Rule 149** |

`mirror(30) ≠ 30` and `complement(30) ≠ 30`. So the proposal's kill 2 is correct: Rule 30 has **no**
reflection or complement symmetry for a Weyl group to act through. Only the shift remains.

## K3 — no cited dimension is a power of 2 (confirms the proposal)

The honest linear carrier of a nonlinear CA is the Koopman/transfer operator on `n`-windows, of
dimension `2^n`. Checked against every dimension the proposal cites:

| dimension | value | `= 2^n`? | nearest `2^floor` |
|---|---|---|---|
| E6 fundamental | 27 | **no** | 16 |
| E6 adjoint | 78 | **no** | 64 |
| E8 adjoint | 248 | **no** | 128 |
| `27² = 9³ = 3⁶` | 729 | **no** | 512 |
| `27³` | 19683 | **no** | 16384 |

So no `V` can *be* the `n`-window state space. Any match is a subrepresentation or a quotient, never
an isomorphism — as the proposal already says.

## K4 — dimension bookkeeping (partly confirms, partly corrects)

```
248 = 78 + 8 + 81 + 81                True    (E8 ⊃ E6 × SU(3) adjoint branching)
27 ⊗ 27  : 729 = 27 + 351 + 351       True
27 ⊗ 27̄ : 729 = 1  + 78  + 650        True
## K6 — the trinification test. DECISIVE KILL, and it is not Rule-30-specific

The proposal's experiment: a colouring `c : {0,1}^L → Z₃` and a permutation `T` of `Z₃` with
`c(F x) = T(c(x))`.

**Killed at every ring length `L = 3 … 14`** — orbit lengths not divisible by 3 exist in all 12 cases.

```
 L   2^L  cycles  min  max   lengths not div by 3
 3     8       1    1    1   [1]
 4    16       4    1    8   [1, 8]
 5    32       2    1    5   [1, 5]
 6    64       3    1    1   [1]
 7   128       9    1   63   [1, 4]
 8   256       5    1   40   [1, 8, 40]
 9   512       3    1  171   [1]
10  1024       6    1   15   [1, 5]
11  2048      13    1  154   [1, 17, 154]
12  4096      12    1  102   [1, 8]
13  8192       5    1  832   [1, 91, 247, 260, 832]
14 16384      18    1 1428   [1, 4, 14, 112, 133]
```

### Why: the all-white state is a fixed point

```
F(0^L) = 0^L      for every L        (0 XOR (0 OR 0) = 0)
```

At a fixed point `x`, equivariance gives `c(x) = c(F x) = T(c(x))`. So `c(x)` must be a **fixed colour
of `T`**, at every fixed point, always.

- **`T` a 3-cycle** — no fixed colour exists. Contradiction at `x = 0^L`, for every `L`, immediately.
- **`T` a transposition** — one fixed colour, so `c(0^L)` is forced; every odd-length orbit must then
  be monochromatic, and any odd non-monochromatic orbit is a contradiction.
- **`T = id`** — survives, and is degenerate (below).

**This uses only `30 : 0 ↦ 0`.** It kills a non-trivial group action on *any* elementary CA with a fixed
point — Rules 30, 90, 110, 184. It is not about E8, not about SU(3), not about `729`. That is the
strongest form the negative can take.

### The surviving case `T = id` carries nothing

If `T = id`, `Φ` is constant on `F`-orbits, so `π(Φ(state))` sees only **invariants** of the dynamics.

| `L` | bit-sum constant on orbits | mod 3 | mod 2 | non-constant orbits |
|---|---|---|---|---|
| 3 | True | True | True | 0 |
| 4 | **False** | False | True | 1 |
| 5 | **False** | False | True | 1 |
| 6 | True | True | True | 0 |
| 7 | **False** | False | False | 8 |
| 8–12 | **False** | False | False | 2–12 |

Bit-sum is non-constant on orbits from `L = 4` upward, so `Φ` cannot see row-0 support, a black cell
at a given depth, or an occurrence of `010` — exactly the observables step 5 needs. **The `T = id`
case satisfies the formalism and carries nothing.**

## K5 — the number 274: found, and it is a relabelling

The proposal said 274 appears nowhere in the repository and asked for its source. **It is there:**

```
scratch/subdiag_inversion_20261103_v1/empty_right_clock_probe_results.json
  "positive_margin_windows": [
    { "p": 7,  "s0": 1, "s_last": 145, "l": 151, "margin_B": 274 },
    { "p": 14, "s0": 1, "s_last": 138, "l": 151, "margin_B": 246 },
    { "p": 21, "s0": 1, "s_last": 131, "l": 151, "margin_B": 218 },
    ...   margin_B: 190, 162, 134, 106, 78, 50, 22
```

`274` is `margin_B` for `p = 7`. The column is an arithmetic progression:

```
p    :   7   14   21   28   35   42   49   56   63   70
margin: 274  246  218  190  162  134  106   78   50   22      step = −28
```

**`margin_B = 302 − 4p`**, equivalently `4·s_last − 306`. An affine function of the window length,
carrying exactly the information "the period-7 window survived to `s_last = 145`." Not an independent
constant.

So `274 − 248 = 26` relates an **affine relabelling of a duration** to a **Lie algebra dimension**. By
the proposal's own §2 test this is dead: 274 is not invariant under re-indexing because it is not
invariant under anything — it is `4·s_last − 306`.

## What else that probe recorded (kept — it is real data)

| field | value |
|---|---|
| `u_per7_exact_spatial_period` | 728 |
| `u_per7_black_cells_per_728_period` | 389 |
| `single_row_perturbation_coalescence` | 30,576 cases, **0** uncoalesced, `max_delta_k = 29` |
| `first_actual_model_u_difference` | 153 |
| counterexample `period_728_refuted_at_depth` | 735 |
| counterexample `monotone_defect_positivity_refuted_at_depth` | 313 |
| counterexample `white_run_le_7_refuted_at_depth` | 8-run at depths 559–566 |

`728` and `389` are coprime, matching `coprime_389_728`. The three counterexamples are the more
interesting content: each **refutes** a proposed shortcut on the actual survivor.

## Verdict on the vessel

| kill | verdict |
|---|---|
| K1 field mismatch | structural, not reached — K6 fires first |
| K2 no point symmetry | **confirmed** — Rule 30 → 86 / 135 / 149 |
| K3 `2^n` vs cited dims | **confirmed** — none of 27, 78, 248, 729, 19683 is `2^n` |
| K4 dimension bookkeeping | `729 = 27²` **does** arise, twice, both reducible; Irges–Zoupanos gives `248 = 78 + 8·1 + 6·27`, **no 729** |
| K5 the number 274 | **found and killed** — `margin_B = 302 − 4p` |
| K6 trinification `Z₃` colouring | **DEAD at every `L`** — the all-white fixed point admits no non-trivial colour action |

**The vessel fails at step 4 for any non-trivial group, before any representation theory is used.**
That is the "first failure" the proposal asked for, with the exact failing input: `x = 0^L`.

## What would have to change to survive

A CA with **no** fixed point, or an action where `T` fixes the colour of every fixed point. Rule 30 under
`recon`'s boundary has `0^L` as a fixed point, so the first escape is closed; the second re-introduces
the degenerate `T = id` case, killed by the invariant table.

Or: drop equivariance at step 4 and keep only "`Φ` is a homomorphism of the transition system" — a
weaker, genuinely different requirement, but then `π(Φ(state))` is not a representation-theoretic
object and the E8 branch has nothing to do.

## Error connectors created

| id | what it kills |
|---|---|
| `EC-VESSEL-FIXEDPOINT` | any non-trivial group action equivariant with an ECA that has a fixed point. General, not Rule-30-specific. |
| `EC-VESSEL-DIM` | identifying a Lie representation with an `n`-window Koopman space: no cited dim is `2^n` |
| `EC-VESSEL-274` | invoking 274 as a constant: it is `margin_B = 302 − 4p` |
| `EC-VESSEL-729` | treating 729 as a state space: it is `27²`, reducible, and absent from the cited paper |

## Status

- **No change to `CQ01Empty`.** Open obligation unchanged: `Unbounded010` for `aPsi` or the gate driver.
- Probes, scripts and this note preserved under `scratch/vessel_kills_20261105_v1/`.
- Literature question 1 (CA ↔ Lie representations) is **unanswered**, not answered in the negative: the
  `perplexity` tool is no longer available in this environment and web search returned no direct prior
  construction. Recorded as a gap, not as "nothing exists."
- Literature question 2 is **partly answered from the primary source** (K4).
```

**So `729` does arise as `27²`.** The proposal asked whether any derivation produces it; the answer
is yes, two of them, and both are reducible representations — which is exactly why K3 still blocks
the identification.

### Correction to the proposal's §4 source list

The proposal points at `bibliography/E8_E6_BREAKING_REFERENCES.md` and Irges–Zoupanos. The actual
LaTeX is present locally at
`Yang-Mills-Mass-Gap-Proof/05_papers_tex/sigma_research/1102.2220.tex`, and its branching (eq. 9) is
**not** the `E6 × SU(3)` one and contains **no 729**:

```
248 = 1(0,0) + 1(0,0) + 1(3,½) + 1(−3,½) + 1(0,−1) + 1(0,1) + 1(−3,−½) + 1(3,−½)
    + 78(0,0)
    + 27(3,½) + 27(−3,½) + 27(0,−1) + 27(−3,−½) + 27(3,−½) + 27(0,1)
```

Check: `8·1 + 78 + 6·27 = 8 + 78 + 162 = 248`. ✓

So the paper produces **`248 = 78 + 8·1 + 6·27`** under `U(1)²`, plus `27 = (3,3̄,1)+(3̄,1,3)+(1,3,3̄)`
under `SU(3)³`. **No `729` is derived there.** The `729` in the source repos has four different
origins and none of them is this paper — as the proposal's own §3 already flags.