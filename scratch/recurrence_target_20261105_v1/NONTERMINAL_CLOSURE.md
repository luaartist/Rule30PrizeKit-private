> **STATUS: §4's hardness conclusion and §5's first bullet are WITHDRAWN.** They claim that the
> unbounded `φ_k` footprint blocks a finite case split, hence the successor theorem. That is false:
> the footprint concerns how hard the output bit `D` is to *compute*, not how hard it is to *prove
> safe*. The successor theorem is **provable** by selecting `D := (¬B) ∧ C`, which forces `BCD ≠ 010`
> and `CDE ≠ 010` for every `E`. See `SELECTION_RULE.md`, `select_output_v4.py` (21/21 seeds survive
> 60 levels; fixed bits 0/21) and `FrontierSelection.lean` (compiles, Lean 4.35.0, EXIT=0).
> §1–§3 stand.

# Nonterminal closure: the right target, and three reasons the obvious proofs fail

Probes: `nonterminal_closure.py`, `frontier_footprint.py`, `block_substitution.py`, and the
independent Wolfram Language re-derivation `wl_A.wls`, `wl_C.wls` (defs in `wl_defs.wl`, milestones
in `wl_A.log`, `wl_C.log`). Status labelled **proved** / **measured**.

## 0. Independent Wolfram Language verification

Every headline number was recomputed in WL from a separate implementation (`wl_defs.wl`, array-row
`go` table) and agrees with Python:

| quantity | Python | Wolfram |
|---|---|---|
| level sizes 10..16 | 49,78,117,186,297,460,696 | **identical** |
| `C_2` at depth 14 | 6 vectors `(0,0)(1,2)(2,1)(2,2)(2,3)(2,4)` | **identical** |
| `L_2` at depth 14 | 14 | **14** |
| `c>0 ∧ g=0` at depths 8..14 | 0 | **0**, and `#c=0 = #g=0` at every depth |
| fixed bit `1` | fails depth 2 on `11` | **same** |
| fixed bit `0` | fails depth 1 on `0` | **same** |
| block `1` / `11` / `10` | `10001001` / `01001100` / `01000001` | **same** |
| `φ_k` footprint | grows with `k` | **same** |

Two bugs found by the port, both worth recording: Python's block test initially ran against terminal
nodes (vacuous — every word "fails" at the first dead end), and the WL `Do` nesting was malformed so
`Tuples[{0,1},L]` stayed symbolic and the iterator did nothing, silently skipping all of Q3. A
milestone log flushed with `PutAppend` is what made the second one visible; `wolframscript` had been
killed by the 30 s ceiling with no output.

The WL run also settles something Python could only imply: for **every odd `k`** tested,
`φ_k` does **not** depend on `d(k)` (`ownBit=False`, k = 3,5,…,15). That is the direct test of the
linear identity below.

## 1. The weaker law is the right target — agreed

```
c(p) > 0  ==>  g(p) > 0        (c = #surviving children, g = #surviving grandchildren)
```

Iterated, this gives arbitrarily long extensions from any nonterminal `p`, hence an infinite path in
`T_W` by König. No quotient, no Myhill–Nerode, no reservoir. On the six observed `C_2` vectors it is
exactly what forbids `(1,0)` and `(2,0)`.

**Measured, depths 8–18, no exceptions.** Sharper: `#{p : g(p)=0}` equals `#{p : c(p)=0}` at *every*
depth (7/7, 10/10, 17/17, 36/36, 60/60, 88/88, 131/131, 221/221). The nodes with no surviving
grandchild are exactly the terminal nodes. That is the form worth proving.

## 2. Not a one-liner: there is no fixed escape bit

| fixed bit | first failure |
|---|---|
| `1` | depth 2, node `11` |
| `0` | depth 1, node `0` |

So the escape bit is context-dependent and any proof needs structure.

## 3. No fixed escape block either, length ≤ 5

Closure would also follow from a fixed word `w` with `p nonterminal ⟹ p·w alive`, since
`p·w·w·w…` is then an infinite path. All `2+4+8+16+32 = 62` words of length 1–5 were tested against
every nonterminal parent. **Every one fails.** Sample:

| `w` | first failing parent |
|---|---|
| `1` | `10001001` |
| `11` | `01001100` |
| `10` | `01000001` |
| `0`,`00`,`01`,`000`… | `01000000` |

## 4. The decisive negative: the frontier has unbounded memory

`d(k)=1` for even `k`, `d(k)=x[(k-1)/2]` for odd `k`, recursion
`go(k,t)=go(k-1,t+1) ⊕ (go(k-1,t) ∨ go(k-2,t))`, `go(1,t)=d(t)`. Because `d(k)` enters `r[k]` exactly
once through the XOR chain while every `∨` term sees strictly lower indices,

    r[k] = d(k) ⊕ φ_k ,     φ_k a function of d(1..k-1) only          (**proved** — shape of the recursion;
                                                                        and `ownBit=False` for all odd k, WL)

so appending `b` at prefix length `n` gives

    r[2n]   = 1 ⊕ φ_{2n}          ** independent of b **
    r[2n+1] = b ⊕ φ_{2n+1}

and the only new `010` windows are `T1 = (r[2n-2], r[2n-1], ρ)`, independent of `b`, and
`T2 = (r[2n-1], ρ, b⊕ψ)` with `ρ = r[2n]`, `ψ = φ_{2n+1}`. A successor proof therefore needs `(ρ,ψ)`
and its next-level image — and that is where it dies:

| `k` | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|---|---|---|
| `φ_k` depends on `x[0..m]`, `m` = | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |

`φ_k` depends on **every** bit below it, linearly growing, no bound. So `(ρ,ψ)` is not a finite
frontier state and **no finite case split can prove the successor theorem**. Sections 2 and 3 were not
bad guesses; they were doomed by this.

The identity `r[k] = d(k) ⊕ φ_k` is itself worth keeping — a proved structural fact about the
reconstruction, and the right skeleton for a context-dependent argument.

## 5. What this means for the route

- The target stands and is the right one. Census support is depths 8–18 (Python) and 8–14 (Wolfram),
  zero exceptions, in the sharper form `g=0 ⟺ c=0`.
- The proof **cannot** be a finite state check (unbounded `φ` footprint) and **cannot** be a fixed
  block substitution (none of length ≤ 5).
- What remains is a genuinely context-dependent induction. The available skeleton is the linear
  identity in §4 plus `alt_even` (`d` is 1 on even indices) — the same pair that produced
  `survivorDriver_self_even` unconditionally.

**Scope, restated because it is easy to lose:** this refutes universal rigidity-only recurrence if it
succeeds, does **not** refute recurrence for the actual survivor, and leaves `CQ01Empty` open. Also,
per review §3, `c>0 ⟹ g>0` must be proved as a statement about surviving a *finite* horizon; it must
not be silently upgraded to an infinite-continuation claim. The uniform-in-depth version is what lets
König run, and uniformity is exactly what an induction on depth must deliver.

## 6. Two of my own overstatements, withdrawn

**"Refining makes congruence worse, not better."** Withdrawn as stated. A fixed-horizon signature can
misdetermine one step because information is cut off at its horizon; raising the horizon moves that
cut-off, it does not repair congruence at the new boundary. More witnesses can also simply reflect
more classes and more comparisons. Supported claim only:

> the tested summaries fail the tested congruence conditions, with explicit witnesses; **no finite
> transition quotient has been established or ruled out.**

**"Six of nine with three exclusions" as structural laws.** Census to depth 18. The exclusions become
universal only after a general proof — which is what §5 is about.

## 7. Terminology cleanup applied

`725998a` retained "tree/Markov property"; patched. `T_W` is a **prefix-closed deterministic labelled
rooted transition system**. No probability law is involved and the word Markov added nothing to the
extension argument.

## 8. Files

| file | role |
|---|---|
| `nonterminal_closure.py` | Q1/Q2/Q3 census (Python), depths to 20 |
| `frontier_footprint.py` | `φ_k` footprint (Python) |
| `block_substitution.py` | fixed-block test (Python) |
| `wl_defs.wl` | `rPrefix`/`survives`, array-row implementation, used by all `.wls` |
| `wl_A.wls` → `wl_A.log` | Q1, Q2, Q6 in Wolfram |
| `wl_C.wls` → `wl_C.log` | Q3 blocks and `φ` footprint in Wolfram |
| `wl_probe.wls`, `wl_smoke.wls` | timing / bring-up probes, kept for provenance |

**Wolfram depth coverage note:** the WL runs stop at depth 16 (`wl_A`) and 13 (`wl_C`) because
`survives` costs ~3 ms per prefix in WL and the harness caps a call at 30 s. Python covers to depth 20.
The WL run is a *cross-check of implementation*, not extra depth — what it adds is an independent
algorithm and the direct `ownBit=False` test, not coverage.

