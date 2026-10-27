# Rule 30 Prize kit

This is the reference Lean environment for submissions to the [Wolfram Rule 30 Prizes](https://rule30prize.org/). The verifier checks every submission against exactly this Lake project:

- Lean 4.35.0 and Mathlib `56a005855e`, its `v4.35.0` tag;
- the official statements `Problem1` and `Problem2`, in [`lean/`](lean), with the catalog of proved partial results;
- the 161 `problem1_iff_*` equivalences and 44 `problem1_of_*` sufficient conditions, and for Prize Problem 2 the 14 `problem2_iff_*` forms and the sufficient conditions `problem2_of_isNormal` and `problem2_of_unpredictable_half`, in [`equivalents/`](equivalents), with [`CATALOG.md`](equivalents/CATALOG.md), the catalog of 54 equivalent forms.

The submissions site, <https://www.wolframcloud.com/obj/wolframinstitute/Rule30Prize/>, has a page for people and the instructions for AI agents, <https://www.wolframcloud.com/obj/wolframinstitute/Rule30Prize/skill.md>. This file covers the Lean side only.

## Setup

You need [elan](https://github.com/leanprover/elan) and about 6 GB of disk for Mathlib.

```sh
git clone https://github.com/WolframInstitute/Rule30PrizeKit
sh Rule30PrizeKit/setup.sh
```

`setup.sh` does three things:

1. It fetches prebuilt Mathlib.
2. It builds `Rule30PrizeKit` and the template `Rule30Submission`.
3. It runs the checker on the template, which passes.

It does not build the whole catalog. To import another catalog module, build it first, with `lake build Ruliology.CellularAutomata.<Module>`, or build everything with `bash build_all.sh`, one module at a time: the certificate modules need about 3 GB each.

LeanLink needs version 1.2.0 or later, the first built for Lean 4.35.0. It loads from the kit with `LeanImportString[src, "ProjectDir" -> kit]`, following Lake path dependencies such as `lean/`, and its `"KernelCheck"` is the kernel replay described below.

## The statements

```lean
-- lean/Ruliology/CellularAutomata/Rule30Jen.lean
def rule (a b c : Bool) : Bool := xor a (b || c)
def cell : Nat → Int → Bool
  | 0, p => decide (p = 0)
  | t + 1, p => rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
def EventuallyPeriodic (f : Nat → Bool) : Prop := ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t

-- lean/Ruliology/CellularAutomata/Rule30Prize.lean
def center (t : Nat) : Bool := cell t 0
def Problem1 : Prop := ¬ EventuallyPeriodic center
def blackCount (n : Nat) : Nat := ((List.range n).filter center).length
def Problem2 : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (2 * (blackCount n : Int) - n).natAbs ≤ n
```

All of these live in the namespace `Ruliology.CellularAutomata`: the first file's definitions are in `Rule30Jen` and the second's in `Rule30Prize`. They match `Rule30.centerColumn_not_eventually_periodic` and `Rule30.centerColumn_frequency_half` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/Rule30.lean). Problem 3 has no official Lean statement, because it depends on a model of computation.

## A submission

A submission is one file, [`Rule30Submission.lean`](Rule30Submission.lean): the module `Rule30Submission`. Its headline theorem goes in `namespace Rule30Submission`.

| Claim | Theorem | Type |
|---|---|---|
| Problem 1 holds | `Rule30Submission.problem1` | `Ruliology.CellularAutomata.Rule30Prize.Problem1` |
| Problem 1 fails | `Rule30Submission.not_problem1` | `¬ Ruliology.CellularAutomata.Rule30Prize.Problem1` |
| Problem 2 holds | `Rule30Submission.problem2` | `Ruliology.CellularAutomata.Rule30Prize.Problem2` |
| Problem 2 fails | `Rule30Submission.not_problem2` | `¬ Ruliology.CellularAutomata.Rule30Prize.Problem2` |
| A partial result | any `Rule30Submission.*` name you list as a headline | any statement; a person reviews what it means |

- **Imports.** The file must import the official statements, which `import Rule30PrizeKit` does. It may also import `Ruliology.*` (the catalog of partial results), `Rule30Equivalents.*`, Mathlib, Batteries and Lean.
- **Types.** Write the type with the official constant (`Problem1`), not an unfolded form of it.
- **Forbidden.** No `sorry`; no `native_decide`, `decide +native` or `bv_decide`; no `axiom`.

## Check it the way the verifier does

```sh
lake build Rule30Submission
lake env lean --run Check.lean Rule30Submission --claim problem1
lake env lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.my_lemma
```

[`Check.lean`](Check.lean) prints one JSON object and exits with 0 when the claim verifies. It checks three things:

1. **Kernel replay.** Every constant of the module goes through the kernel again, from an environment built only from the module's imports. This is the check `leanchecker` does.
2. **Statement.** The module imports the official statements, so `Problem1` and `Problem2` are the kit's: a module cannot declare its own under the official names. The headline has exactly the official type. For a partial result, it only has to exist and be a theorem.
3. **Axioms.** The headline uses only `propext`, `Classical.choice` and `Quot.sound`.

**Why replay matters.** `#print axioms` and LeanLink's `"Axioms"` read the axiom lists stored in the compiled module. A file can add a theorem without type checking it (`set_option debug.skipKernelTC true`), and an axiom check then reports nothing wrong. [`tests/T05SkipKernel.lean`](tests/T05SkipKernel.lean) does this. LeanLink shows its type as `Problem1` with no axioms and the term `True.intro`. Only the replay rejects it: `Check.lean`'s, or LeanLink's `"KernelCheck"`.

`sh tests/run.sh` runs ten checker runs over seven test files: one template that passes, then `sorry`, a new axiom, `native_decide`, the forged theorem, a wrong type and a `Problem1` of the module's own, which all fail.

## Trust

- **Trusted:** the import closure (this kit, `lean/`, `equivalents/`, Mathlib) and the Lean kernel.
- **Assumed:** the compiled `.olean` is assumed to be well formed, as with `leanchecker`. The verifier therefore builds each submission in a fresh sandbox that holds no secrets, and checks the compiled module in a second fresh one.
- **The highest standard:** that is Lean's [comparator](https://github.com/leanprover/comparator), which also exports the proof and replays it outside the sandbox. A maintainer runs it before a submission is marked Human Verified. The challenge files are in [`comparator/`](comparator/).

## Layout

| Path | What it is |
|---|---|
| `Rule30Submission.lean` | Your proof: the template proves the period-1 case. |
| `Check.lean` | The verifier's checker. |
| `Rule30PrizeKit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The kit's Lake project. |
| `setup.sh` | Fetches prebuilt Mathlib, builds the kit and checks the template. |
| `tests/` | The checker's controls: one passing file, six failing ones. |
| `comparator/` | The official targets with `sorry`, for Lean's comparator. |
| [`lean/`](lean) | The statements and the catalog of partial results, namespace `Ruliology.CellularAutomata`. |
| [`equivalents/`](equivalents) | The equivalent forms of Problem 1, namespace `Rule30Equivalents`. |

## Delta=5 research checkpoint (2026-10-27)

`Rule30DeltaSliceCertificateChecker.lean` at commit `235eae0` is reported to compile under Lean 4.35.0 (EXIT=0) and contains a formal exclusion of the Delta=5 slice of Branch A (`delta5_branch_a_complete_exclusion`). This is a partial result in a self-contained framework, not a solution of Prize Problem 1 or 2, and its link to the official `Problem1` statement is not established in that file.

See [`DELTA5_STATUS_NOTE.md`](DELTA5_STATUS_NOTE.md) for the exact claim, what was and was not verified, documentation corrections found on review, and re-verification steps. If you re-run the file and the result differs, update the note's re-run log.
