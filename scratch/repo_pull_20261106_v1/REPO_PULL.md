# Repo pull: what actually exists, verified

## The specific question answered

**At `n = 5`, `p(5) = 11` vs the Golden-Mean count `F₇ = 13`. The two missing 5-grams are:**

```
00000
10101
```

`gm_missing.py` (`N = 120,000`): the factor set of `u_empty` is a **subset** of the Golden-Mean words
at `n = 3, 4, 5` (`extra = 0` at every length), zero `11`-positions in the whole prefix, so the
`u_s ∧ u_{s+1} = 0` invariant your theorem proves is confirmed exactly. The deficit at `n = 5` is
therefore entirely "GM words that never occur", and they are the two extremes — **all-white** and
**perfectly alternating**. `10101` is the natural first casualty of the `{3,5}` gap law (it needs four
gap-3 steps in a row, and `(3,3)` occurs exactly once in the whole recorded post-onset sequence).

## Stacks — pulled, and the reusability answer

```
Stacks:  f8e70c5dd -> 5ed82d146  (v4.35.0, 2 commits pulled, clean tree)
         lean-toolchain: leanprover/lean4:v4.35.0
         62,972 .lean modules
```

**Same toolchain as `Rule30PrizeKit` (`v4.35.0`)** — so it is *installable* alongside our work with no
version surgery. That is the literal answer to "is it reusable": mechanically yes.

But the honest answer to the real question — *what can you build on it* — is that **for this project,
nothing**. Stacks is 63k modules of algebraic geometry (schemes, sheaves, cohomology of quasi-coherent
sheaves, EGA/SGA tags). `CQ01Empty` needs none of it. Its reusability is real but belongs to a
different customer: any project that needs schemes and their cohomology. Our substrate is **Mathlib
alone** (all eight `Ruliology` modules and all 103 `equivalents` modules import Mathlib, not Stacks).

The one genuine cross-link worth noting: `equivalents/DiophantineGraph.lean` uses
`Mathlib.NumberTheory.Dioph` — the *same* Mathlib that Stacks sits on. That is the shared floor, and
it is Mathlib, not Stacks.

## Weil conjectures — a statement, not a proof

The pull of "the Lean formalization of the proof of the Weil conjectures (I–IV)" **does not exist**,
and I want to be exact about what does:

`LeanEval/AlgebraicGeometry/WeilConjectures.lean` in `leanprover/lean-eval` (cloned, HEAD `85a88c3`):

```
49 lines, 1 theorem, 1 sorry, 0 lemmas proved
@[eval_problem] theorem weil_conjectures (F : Type*) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, A 0 = {1} ∧
      (∀ i ≤ 2 * d, A (2*d - i) = (A i).map (Nat.card F ^ d / ·) ∧
        (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
        ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
      ∀ (E : Type _) [Field E] [Algebra F E] [FiniteDimensional F E],
        Nat.card (Spec.map (algebraMap F E) ⟶ X) =
        ∑ i ∈ Finset.Iic (2*d), (-1)^i * ((A i).map (· ^ Module.finrank F E)).sum := by
  sorry
```

This is a **benchmark problem statement** (note `@[eval_problem]` and the `sorry`), transcribed from
Deligne's *La conjecture de Weil I*. It is an excellent, precise statement — rationality of the zeta
series, `A₀ = {1}`, the functional equation `A_{2d−i} = q^d/Aᵢ`, invariance under `Aut(ℂ)`, the
Riemann-hypothesis clause `‖α‖ = √(q^i)`, and the Lefschetz trace formula. **Nothing in it is proved.**

The nearest thing to a *proof* project:

```
chrisflav/proetale — "Proétale cohomology in Lean", 380 commits, WIP
  goal: formalise BS13 Theorem 5.6.2, giving H^i(X_ét, Q̄_ℓ) = H^i(X_proét, Q̄_ℓ)
  explicitly labelled work in progress; not Weil I–IV, not complete
```

So: a `sorry`'d statement of Weil I's content exists in Lean; étale cohomology itself is early-WIP.
There is **no** Lean proof of Weil I–IV, and no repo claiming one that I could find. If you have a
specific repo in mind, the title alone will not settle it — the test is `#print axioms`: a real proof
of Weil must not depend on `sorryAx`.

## The practical reusability test, run rather than assumed

```
Stacks/lakefile.toml:  name = "Stacks", requires mathlib @ rev "v4.35.0"
Stacks/.lake/packages/mathlib : does not exist        <- not even fetched
Stacks .olean files           : 0                     <- nothing built
Stacks modules                : 62,972
```

So the three-tier answer:

| question | answer |
|---|---|
| Same toolchain as `Rule30PrizeKit`? | **yes** — both `leanprover/lean4:v4.35.0`, both Mathlib `v4.35.0` |
| Does it contain anything Rule-30-relevant? | **no** — schemes, sheaves, EGA/SGA-scale cohomology |
| Usable right now? | **no** — zero oleans, Mathlib not even fetched; a cold build of 63k modules |

**Verdict on "the true test of a foundational library is what you can build on it":** the test is fair,
and for *this* project Stacks scores **zero, correctly**. But that is not a defect in Stacks — it is a
statement about which mathematics `CQ01Empty` needs. Our eight `Ruliology` modules import **core Lean
only**; the 103 `equivalents` modules import **Mathlib only**. Stacks has never been in that
dependency cone and should not be.

The one place Stacks-style content *would* become relevant is if `CQ01Empty` were ever attacked via
Diophantine/definability machinery at scale — and even then the dependency is Mathlib's
`Mathlib.NumberTheory.Dioph`, which `DiophantineGraph.lean` already uses. **Stacks is not on the
critical path at any depth I can see.**

## What the three pulls actually buy this project

| repo | what it is | usable? |
|---|---|---|
| `Stacks` (pulled to `5ed82d146`) | 63k modules of algebraic geometry, same toolchain | builds nothing today; wrong mathematics |
| `leanprover/lean-eval` (HEAD `85a88c3`, 2,101 .lean files) | 2,101 benchmark problem **statements** | **yes, immediately** — a template for what a `sorry`'d target with a precise signature looks like, and a corpus of statement-writing style |
| `KitaKen1/erdos-1187-lean` (`green-tao-lean`) | 6 files, Erdős #1187, statement + counterexample | **yes, as a pattern**: statement-only + falsification is exactly the house style we already use |
| `chrisflav/proetale` (not cloned; read) | WIP pro-étale cohomology, 380 commits | not cloned — it requires its own Mathlib build and has no CA content |

**The genuinely reusable artifact from this pull is `WeilConjectures.lean`, and its value is
structural, not mathematical.** Look at what it demonstrates:

1. A hard open problem stated **exactly**, in 49 lines, with `@[eval_problem]`.
2. The statement carries its own honest scope note ("does not include the identities between sizes of
   the multisets and the Betti numbers...").
3. `sorry` is the terminator, and the file is *the deliverable* — nobody pretends it is a proof.

That is precisely the discipline our `GOALPOST.lean` / `BUILD.lean` / `UEmpty.lean` files aim at, and
it is a useful external reference point: the community standard for "formalized statement of an open
problem" is a `sorry`'d theorem with a reference list, not a proof-shaped argument.

## Where this leaves the CQ work

Nothing here moves `CQ01Empty`. What it does is calibrate expectations:

- **Weil I–IV is not formalized in Lean.** If a repo claims otherwise, check `#print axioms` for
  `sorryAx` — that is the only test that distinguishes statement from proof, and it is the test I have
  been applying to our own files (`AXIOM_LEDGER.md`, 54 clean / 2 admitted).
- **Green–Tao is not formalized in Lean.** The repo at that URL is a different, much smaller problem,
  and it is *falsified* in its second half.
- **Stacks is real, maintained, and irrelevant here** — and saying so is the honest use of it.

The one actionable observation: `lean-eval`'s 2,101 statements are a corpus of precisely-worded targets.
Our `stationary_target` and `reverse_test` are in the same idiom. If the goal is to make the CQ work
*legible* and *probeable* by others, aligning those two declarations with the `@[eval_problem]`
convention (statement + reference + `sorry` + explicit scope note) would be a concrete improvement to
the artifact — and it is the kind of thing Stacks-style foundational work is actually good for
establishing: a **convention**, not a lemma.

## Not claimed

`CQ01Empty`, the growth statement, `Q01`, `3A`, `Problem1`. Also not claimed: that any Lean proof of
Weil I–IV or Green–Tao exists. Both were searched for and neither was found; if either exists under a
name I did not try, the test is `#print axioms`, not a title.

`KitaKen1/erdos-1187-lean` (cloned as `green-tao-lean`, depth 1):

```
6 .lean files; no lakefile, no Mathlib dependency
FirstStatement.lean   — statement only, no proof
SecondStatement.lean  — statement only
SecondSolution.lean   — proof that the SECOND statement is FALSE (modulo-4 counterexample)
README: "A Lean solution for the first question is not included."
        "developed with assistance from OpenAI Codex, GPT-5.5 xhigh"
```

This is **Erdős Problem #1187** (monochromatic prime APs in every finite colouring), not the
Green–Tao theorem (which is about the *uncoloured* primes: `∃` arbitrarily long prime APs). The
second question is answered **negatively** by a parity argument — every prime AP of length `k ≥ 3`
with prime common difference must have `d = 2` or `d ≡ 0 (mod 2)`, so a 2-colouring kills it.

**No Lean formalization of Green–Tao exists in this repo, and none was found.** Green–Tao needs
Szemerédi's theorem (density) + the Green–Tao transference principle + GH(s) for primes — Mathlib has
pieces of Szemerédi-adjacent combinatorics but nothing approaching this.