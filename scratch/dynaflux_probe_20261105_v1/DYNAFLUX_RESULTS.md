# DynaFlux probe — what the C# actually does, and a deadlock in it

Source: `D:\full_workspace_backup_new\DynamicFluxSystem\DynamicFluxConsole\Program.cs` (15.6 KB) and
its build artifact `obj\Debug\net9.0\DynamicFluxConsole.dll` (17,408 B, 2025-05-15). Pure Python port
in `probe_dynaflux_periodicity.py`, exact rational arithmetic.

Date: 2026-11-05. Nothing here bears on `CQ01Empty`.

## 1. The formula in the code is not the formula in the notes

`CalculateDynamicFluxPrime()`:

```csharp
double F = RegulatorActive ? 1.0 : 0.0;
double dynamicFluxPrime = S - (Alpha * CurrentFlux) + DeltaM + U - F;
CurrentFlux += dynamicFluxPrime;
```

defaults `S=2.0, Alpha=0.1, DeltaM=0.5, U=1.0, G(0)=5.0, ThresholdBarrier=50`.

**No `M(t)`, no `P(t)`, no accumulated `T(t)`, no `sin`/`cos`, no `ESP.getFreeHeap`** in this file. The
formula quoted in earlier notes —

```
G(t) = S − αG(t) + ΔM + U + M(t) − P(t) − T(t),    T(t) = Σ e(i)G(i)
```

— is **a different variant**, not present in this tree. It may live in one of the other ~24
`DynamicFlux*`/`DynoFlux*` directories on `D:`; not located here (recursive scans of
`D:\Final_Workspace` and `E:\workspace` timed out).

**Consequence:** `EC-DF-2` ("DynaFlux contracts, Rule 30 expands") was reasoned from the `T(t)`
variant and is **unsupported by this source**.

## 2. What the dynamics actually are

`G' = S − αG + ΔM + U − F`, uncontrolled fixed point

```
G* = (S + ΔM + U)/α = (2 + 0.5 + 1)/0.1 = 35        (barrier = 50)
```

A leaky integrator with bang-bang control and hysteresis. No chaos, no spatial structure, no CA.

## 3. Correcting my own claim: bounded ≠ finite

I said earlier that "DynaFlux's state is finite and bounded, so periodicity is forced by pigeonhole."
**Wrong.** Measured:

| setting | exact state repetition? |
|---|---|
| fixed parameters, exact rational `G` | **no** — 40 of 84 runs never repeat in 400 steps |
| same, `G` rounded to integers | **yes** — 12 of 12, **period 1** |
| `Program.cs` random parameters | period 1, onset 1–13 |

`G` converges monotonically to `35` through the rationals and **never attains it**, so no two states
are ever equal. The state space is **bounded but infinite** — a rational interval. Pigeonhole needs
**finite**, not bounded.

Same error as twice earlier tonight (`windowRadius` growth treated as "finite state with a big
constant"; "finite cap" treated as "content-free"). **Bounded, continuous, and finite are three
different properties** and I keep collapsing them.

## 4. A real defect: the rollback deadlocks the plant

```csharp
CurrentFlux += dynamicFluxPrime;
if (CurrentFlux > ThresholdBarrier) {
    Console.WriteLine("ALERT: Threshold barrier exceeded! Rolling back...");
    CurrentFlux = _previousFlux;
}
```

When `G* > 50`, i.e. **`ΔM + U > 3.0`**, `G` climbs to just below the barrier, every increment
overshoots, and the rollback fires **every step forever**. `_previousFlux` is reassigned each call, so
it always holds the same frozen value:

```
dM+U   rollbacks (600 steps)   frozen?
 3.0          0                 no
 3.2        571                 YES
 3.4        577                 YES
 5.0        589                 YES
 7.8        594                 YES
```

**The safety mechanism locks the system it protects.** There is no recovery path:
`CheckForSafeRecovery` only clears `RegulatorActive`, and `F` is not what fires the rollback — the
barrier is. Once `ΔM + U > 3.0`, `G` is frozen permanently regardless of alerts.

`Program.cs` samples `ΔM ∈ [−0.2, 1.3]` and `U ∈ [0, 2.0]`, so `ΔM + U` reaches **3.3** — the defect
is reachable on the default distribution, near the top of the range.

### And 274 was a red herring, again

At `ΔM = 1.3, U = 2.0` the rollback count came out as **274** in a 300-step run. Same number as
`margin_B` in the Rule 30 probe, and meaningless in both places:

- here: "steps before the freeze", shown by the table to be an artefact of run length and parameter,
  not a constant (3.2 → 571, 3.4 → 577, 7.8 → 594, unbounded in the step count);
- there: `302 − 4p`, an affine relabelling of a duration.

**A small integer appears in any two unrelated computations.** `EC-VESSEL-274` confirmed a second
time, independently, by accident. That is the useful outcome: the *method* that catches numerology
worked on its first real test, on a number neither agent was looking for.

## 5. The comparison that actually holds

| | state space | eventual periodicity |
|---|---|---|
| DynaFlux, continuous | bounded, **infinite** | not forced; no exact repetition observed |
| DynaFlux, discretised | **finite** (≤ 408 states) | forced, observed with **period 1** |
| Rule 30 reconstruction | **discrete but unbounded** (`windowRadius c = \|c\|+1`) | open |

The distinction is **discrete-and-finite**, not bounded. DynaFlux's `G*` saturation makes the
discretised version trivially periodic (period 1); Rule 30 has no attracting point, which is why the
same pigeonhole gives an answer there and none here.

**DynaFlux is not a model of the Rule 30 obstruction. It is a model of the case where the obstruction
is absent**, for a reason statable in one line: its fixed point attracts and its state is finite once
discretised.

## 6. On the "gap" question

The meaningful form of the analogy, and it is already instantiated here:

> A mass gap says there is a strictly positive minimum excitation energy. The Rule 30 analogue is the
> rigidity constant: `BandAgree W t u ⟹ W + 25 < u` — agreement **cannot** persist past a fixed
> offset. That is a gap, and `25` is its size.

And it does not close anything because of **gap scaling**, not gap size:

```
gap needed to bite:  ~ u − 25,  grows linearly with position
gap actually proved:  constant 25
```

A gap that does not scale with the system is invisible in the limit. That is what "dead space" means
here, and this project's probes have shown it from five directions — pool, horizon, cone, decimation,
density. **The 30-unit improvement `c: 25 → 55` would close it, and
`rigidity_shortfall_of_demand` shows `P` and `K` cannot supply it.** That is the honest content of the
analogy: there *is* a gap, it is real, and it is the wrong size for the space it sits in.

## Status

- **No change to `CQ01Empty`.**
- `EC-DF-2` **unsupported by local source** — the `T(t)` variant it describes is not in this tree.
- New: `EC-DYNAFLUX-DEADLOCK` — rollback freezes `G` permanently when `ΔM + U > 3.0`.
- New: `EC-BOUNDED-NOT-FINITE` — bounded ≠ finite; pigeonhole also needs discreteness.
- Probe, port and this report preserved in `scratch/dynaflux_probe_20261105_v1/`.