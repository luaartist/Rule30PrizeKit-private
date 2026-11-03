# Provenance notes — §1u correction, extracted structure, failure log

## 1. Corrections (the §1u retraction, in full)

| # | Retracted claim (§1u header, module lines 10361–10370) | Why it is wrong | Replacement |
|---|---|---|---|
| 1 | "take a phase `phi < P` with `cell phi 0 = false`"; periodicity of `n ↦ cell (phi + n*P) 1` suffices | a period block generally has **several** false phases; the OR equals column `+1` on **all** of them, so one phase says nothing about the others | quantify over every `r < P` with `cell (T + r) 0 = false` (35do) |
| 2 | that single-phase form is "strictly weaker" than `e.p.(col +1)` | with claim 1 fixed it is **equivalent** to `e.p.(c ∥ r)` by decimation (35dl); weaker than column `+1` being periodic, but that was never the target | recorded as a **restatement** of 35dc (35do), not new ground |
| 3 | empirical test: compute `cell (phi + nP) 1` on the real automaton | phases exist only under `hcenter`; the real centre is not periodic, so the test evaluates an if-statement whose antecedent is false | dropped entirely; the simulator survives only as a calibration tool |

The §1u *proofs* 35db–35dd are correct and byte-identical. Only header prose was amended; the
original text remains below the `RETRACTED 2026-11-03` marker at module line 10361.

## 2. Extracted structure (E1–E3)

Only relations that can be stated and checked as pure mathematics were taken from the external note.
Adopted identifiers are ordinary mathematical ones. Nothing else was carried over.

- **E1. Retraction onto fibres.** A map `π : X → Y` with `π ∘ π = π`, the total space the disjoint
  union of the fibres `π⁻¹ y`. Instance on `ℕ`: `π_P n = n % P`. This is the shape of the decimation
  lemma (35dl); it supplies vocabulary only and adds no mathematics.
- **E2. Bounded-defect compatibility.** The exact condition `π ∘ F = F̂ ∘ π`, and its approximate
  form `d (π (F x)) (F̂ (π x)) ≤ ε`. With no metric available the usable discrete form is a locality
  radius: coordinate `c` at `t+1` is determined by the window `{i : |i − c| ≤ k}` at `t`. For Rule 30
  the radius is `|c| + 1` — checked at `c = 0` (radius 1, 35de) and `c = 1` (radius 2, 35df), both
  **0 axioms**. This is the obstruction in quantitative form: bounded only at `c = 0`, unbounded as
  `|c| → ∞`. **The only adopted idea that changes content.**
- **E3. Additively decomposed invariant.** An invariant `I (F x) = I x` splitting as `I = Σ_i I_i`;
  discrete instance is a Hamming weight over a window, additive across a partition. Adopted as a
  target only; **not stated, not claimed to exist** (item 12).

## 3. Failure log — every compile failure, with its type

| # | Exact failure | Type | Fix |
|---|---|---|---|
| 1 | `omega could not prove` goal `0 < P * Q` (`counterexample may satisfy b ≥ 1, a ≥ 1`) | tactic — omega treats products as nonlinear | `Nat.mul_pos hP hQ` |
| 2 | `error(lean.unknownIdentifier): Unknown identifier 'le_trans'` on `le_trans (le_max_left _ _)` | library gap — bare `le_trans` / `le_max_left` are Mathlib, not core | `Nat.le_trans (Nat.le_max_left T1 T2)` |
| 3 | `'show' tactic failed, pattern (f (t + P*Q) \|\| decide (g (t + P*Q) = f t) \|\| g t) = true is not definitionally equal to target (fun n => f n \|\| g n) (t + P*Q) = …` | **syntax/precedence** — after a beta-redex, `=` bound inside the disjunction | drop `show`; `simp only [hfm, hgm]` |
| 4 | `rewrite failed: Did not find an occurrence of r + (n + P₀) * P in (fun n => f (r + n * P)) (n + P₀) = …` | beta-redex blocks `rw` | `change f (r + (n + P₀) * P) = f (r + n * P)` first |
| 5 | `Unknown identifier 'le_rfl'` | core vs Mathlib | `Nat.le_refl P` |
| 6 | `Unknown identifier 'k'` after `subst hrk'` | `subst` eliminated the wrong variable (k := r, not r := k) | avoid `subst`; derive `hres'` by `rw [hrk']` and use `r` |
| 7 | `Type mismatch: h (t - N) hn has type (fun n => f (N + n)) (t - N + P) = …, expected f (N + (…)) = f (N + …)` | unreduced beta type in an existential witness | `simpa using h (t - N) hn` |
| 8 | item 5: `Type mismatch Nat.add_comm … expected t / P * P + t % P = (t / P * P + t % P) % P + …` | **over-rewriting** — `rw [← hdiv]` also rewrote the `t` *inside* `t / P` and `t % P` | never rewrite `t` in place; build `ht_eq` from `hdiv.symm.trans` and `key` from `hsub` |
| 9 | duplicate declarations: `DeterminedByWindow`, `period_mul_right`, … `has already been declared` | probe re-declared what §1v had transplanted | probe retired to `lean_archive/left_permute_decimation_probe_superseded.lean` |
| 10 | `unsolved goals` at `cases cell (T + r) 0 <;> simp_all` | `simp_all` did not consume `hc : ¬ cell (T+r) 0 = false` | explicit `cases h : cell (T + r) 0` with `exact absurd h hc` / `rfl` |

No failure in this list was a **mathematical** obstruction. Two things came close and are worth
recording as content rather than as bugs:

- The product-of-periods step (failure 1) is the natural place a choice function would have appeared.
  It was avoided by `period_mul_right` (35dg) multiplying inside `Prop`.
- The division alignment (failure 8) was the only genuinely delicate step; the resolution was to
  never substitute `t` in place, which is also the reusable lesson.

## 4. Where the obligations stand

| # | block | status |
|---|---|---|
| 1–9, 11 | decimation core, corrected iff, closure, locality radii | **PROVED** in §1v |
| 10 | `eventuallyPeriodic_of_residues_uniform` | `sorry`, archived, unused — the general converse landed so the fallback was never needed |
| 12 | `windowWeight` invariant target | not stated |
