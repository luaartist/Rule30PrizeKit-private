# Trans-Planckian Research Interface to the Continuation Cache

## What was found

The downloaded debate framework includes an executable `TransPlanckianSystem` state machine. Its mutable state is:

```text
time
temperature
G_t
energy
entropy
particles (N × 5 array)
history arrays
```

Its public transition is `step(dt)`, which calls `evolve_G_t`, `apply_forces`, and sometimes `add_energy`. `export_data` writes parameters, full history, and a final-state summary to JSON.

The source hashes inspected for this bridge are:

```text
trans_planckian_simulator.py
fdcf7c89d93e966457c71eedc1200369677b26c35a9cac0f74f0a092862c8462

validate_physics.py
71e8d1a3638dd247834d4f1efe90b69f45e80fba0e6ea52020de54812a31fe31

main_paper.tex
e8aa3bfa082a3ceb27e4cdef156dfc890d93b63dad480c8d57f91efb7e5143ca

multi_planetary_visualizer.py
8118052bd0d7330178e2e96f26a1e4ac26db4be38823469365e6dbd471d1a998

365_days_earth_eternity.png
6851ab44d4a320c79fe73d4edc5e2d91f4a89ffddc203a683cbb00d8d92d7da9
```

## Engineering assessment

The simulator is useful here as a **state-machine and checkpoint-design example**, not as established trans-Planckian physics.

Important limits:

- Particle initialization and `evolve_G_t` use NumPy randomness.
- The export omits NumPy RNG state.
- It does not provide an import/resume method.
- The final-state export omits particle coordinates and therefore cannot reproduce the next force update.
- `dt` is accepted by `evolve_G_t` but is not used in its `G_t` update formula.
- The validation script evaluates formulas chosen by the same code; it does not independently validate the physical model.
- Printed phrases such as “computational proof” and “verified” exceed what numerical simulation establishes.

Therefore, the current JSON export is an observation log, not a portable continuation.

## Concrete bridge

The proof-continuation cache can carry an **external-state adapter descriptor** alongside a Lean-accepted continuation. The descriptor must never affect semantic acceptance. A reproducible Trans-Planckian resume value would need:

```text
adapter schema/version
simulator source SHA-256
step index and exact time
dt and all model parameters
temperature, G_t, energy, entropy
complete particle array with dtype and shape
NumPy bit-generator type and state
history policy: full / digest / omitted
state payload SHA-256
```

A cache lookup remains keyed by the exact Rule-30 proof state and checker hash. The external snapshot is optional value metadata:

```text
proof key -> [Lean-accepted continuation, cost, evidence, optional external state]
```

This avoids mixing claims. Lean evidence answers whether a certificate continuation is accepted. External state answers whether a numerical process can resume reproducibly.

## Relation to the 365-day image

The screenshot displays a finite `GraphDistance[..., 365, All]` computation and a correlation-decay series. It is evidence of a 365-step visualization, not a limit as time tends to infinity. To become theorem-relevant it needs the graph definition, update operator, summary map, and a preservation theorem. The source expression producing the screenshot was not found in the two downloaded folders.

## Theorem-shaped next step

For any deterministic adapter state `x`, define:

```text
snapshot(x)   -- canonical portable encoding
restore(snapshot(x)) = x
step(x) = x'
```

The first software invariant should be round-trip and transition reproducibility:

```text
restore(snapshot(x)) = x
step(restore(snapshot(x))) = step(x)
```

For a Rule-30 proof invariant, this is only infrastructure. The mathematical theorem must still state and prove that the retained proof summary is preserved and that its terminal condition obstructs every candidate in scope.
