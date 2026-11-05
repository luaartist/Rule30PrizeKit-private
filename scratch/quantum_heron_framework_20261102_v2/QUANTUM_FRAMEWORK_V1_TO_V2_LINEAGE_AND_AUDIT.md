# Quantum-to-Formal Framework Lineage (`v1` $\to$ `v2`) & Technical Audit Resolution

## 1. Non-Destructive Versioning & Repository Lineage

In accordance with strict non-destructive repository versioning, **no `v1` baseline files were overwritten or gutted**:

- **`v1` Preserved Baseline (`vessel-production`)**:
  - [`backend/internal/neural/ibm_fez_156_catcher.py`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/ibm_fez_156_catcher.py) is preserved untouched at its exact original Git blob SHA `dc50dfdb6d596e5d32022b935069ede011f292bb` (`193` lines).
  - [`backend/internal/neural/quim_156_virtualizer.py`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/quim_156_virtualizer.py) is preserved untouched (`123` lines).
- **`v2` Framework-Integrated Modules (`vessel-production` & `Rule30PrizeKit-private`)**:
  - [`backend/internal/neural/ibm_fez_156_catcher_v2.py`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/ibm_fez_156_catcher_v2.py)
  - [`SoftwareSystemModel/qiskit_circuits/rule30_heron_framework_v2.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/rule30_heron_framework_v2.py)
  - [`SoftwareSystemModel/qiskit_circuits/rule30_heron_framework_v2_report.json`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/rule30_heron_framework_v2_report.json)
  - [`scratch/quantum_heron_framework_20261102_v2/`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/quantum_heron_framework_20261102_v2) (mirrored in `Rule30PrizeKit-private`)
  - [`scratch/placeholder_theoretical_branches_20261101_v1/QuantumDuality_PrologueBridge.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/QuantumDuality_PrologueBridge.lean) (Layer 5 `v2` formal verification with `0 sorryAx`).

---

## 2. Integration of Existing `vessel-production` Quantum Infrastructure

Rather than reinventing logic in a single standalone file, `v2` wires together the existing modules across `vessel-production`:

| Existing Module in `vessel-production` | Role in `v2` Integrated Framework |
| :--- | :--- |
| [`SoftwareSystemModel/qiskit_circuits/ibm_heron_156_coupling_map.json`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/ibm_heron_156_coupling_map.json) | Live `ibm_fez` Heron coupling map (`artifact_id = "IBM_HERON_156_COUPLING_MAP_v1"`, `source = "live_ibm_runtime"`, `156` qubits, **`176` undirected physical couplers = `352` directed arcs**, `max_degree = 3`, `avg_degree = 2.256`). |
| [`SoftwareSystemModel/qiskit_circuits/qiskit_noise_mitigation.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/qiskit_noise_mitigation.py) | `post_select_valid_subspace(counts, num_sites=6)` and `compute_color_entropy(p1, p2, p3)` filtering computational-basis (`Z`-basis) shots against `|11>` leakage (`q0 == 1 and q1 == 1`). |
| [`SoftwareSystemModel/qiskit_circuits/su3_lgt_penalty_mitigation.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/su3_lgt_penalty_mitigation.py) | Passive `Z`-diagonal Gauss-law energy penalty $H_{\text{pen}} = \lambda G^2 \implies R_{ZZ}(2\lambda\,dt)$ that suppresses $|11\rangle$ leakage with **0 mid-circuit ancilla measurements**. |
| [`SoftwareSystemModel/qiskit_circuits/su3_circuit_builder.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/su3_circuit_builder.py) | `SU3RingCircuitBuilder(num_sites=6)` synthesizing the 12-qubit dual-rail SU(3) Trotter ring with native `RZZ` Gauss-law protection. |
| [`SoftwareSystemModel/qiskit_circuits/run_gate_g2_heron_transpilation.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/run_gate_g2_heron_transpilation.py) | Gate-G2 4-topology benchmark (`ibm_heron_156`, `linear_chain_156`, `random_deg3_156`, `all_to_all_unconstrained`) and Heron r2 calibration constants (`HERON_CZ_DURATION_NS = 48.0`, `HERON_T2_MEDIAN_US = 112.6`, `HERON_COHERENT_CZ_LIMIT = 475`). |
| [`backend/internal/neural/quim_156_virtualizer.py`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/quim_156_virtualizer.py) | 156-node discrete ternary cohomology tracker (`{-1, 0, +1}`) synthesizing the 6-parameter normalized phase vector. |

---

## 3. Resolution of the 5 Technical Audit Points

### Audit Point 1 & 2: Non-Destructive `v1` Preservation & Synced Remote Commits
- `v1` [`ibm_fez_156_catcher.py`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/ibm_fez_156_catcher.py) remains at blob SHA `dc50dfdb6d596e5d32022b935069ede011f292bb`.
- All new functionality resides in versioned `v2` modules committed and pushed to both `vessel-production` (`origin/main`) and `Rule30PrizeKit-private` (`origin/chair-ladder-2026-10-23`).

### Audit Point 3: Eliminating Mid-Circuit $X \otimes X$ Backaction on $\operatorname{span}\{|00\rangle, |01\rangle, |10\rangle\}$
- **Physical & Mathematical Diagnosis**:
  - The 0-controlled Givens preparation `ry(theta1, q0); x(q0); cry(theta2, q0, q1); x(q0)` prepares $|\psi\rangle = a_{00}|00\rangle + a_{01}|01\rangle + a_{10}|10\rangle$ with strictly zero $|11\rangle$ amplitude ($p_{11} = 0$).
  - However, $(X \otimes X)|00\rangle = |11\rangle$. Consequently, applying a mid-circuit $X \otimes X$ check (`h(anc); cx(anc, d0); cx(anc, d1); h(anc); measure(anc)`) projects $|00\rangle$ onto $\frac{|00\rangle \pm |11\rangle}{\sqrt{2}}$, inducing $p_{11} = \frac{1}{2}|a_{00}|^2$ leakage into $|11\rangle$ (`max_p11_induced_by_v1_midcircuit_xx = 0.34525845`).
- **Resolution in `IBMFez156CatcherV2` (`max_p11_leakage_v2 = 0.0`)**:
  1. `protection_mode="z_basis_projector"`: Measures only in the computational $Z$ basis at the end of the circuit to evaluate the exact leakage projector
     $$\Pi_{11} = |11\rangle\langle 11| = \frac{I - Z_0 - Z_1 + Z_0 Z_1}{4}$$
     and feeds the counts into `post_select_valid_subspace` (`leakage_fraction_p11 = 0.0`, `0` rejected shots out of `4092`).
  2. `protection_mode="rzz_gauss_penalty"`: Applies the passive $Z$-diagonal Gauss-law energy penalty $R_{ZZ}(2\lambda\,dt)$ from [`su3_lgt_penalty_mitigation.py`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/su3_lgt_penalty_mitigation.py), which commutes with $\Pi_{11}$ and requires **zero mid-circuit ancilla measurements** (`max_p11_leakage_v2 = 0.0`).
  3. `protection_mode="nondestructive_ccx_pi11"`: Extracts the exact $\Pi_{11} = |11\rangle\langle 11|$ syndrome via `ccx(d0, d1, anc_pi11)`. Because $\operatorname{span}\{|00\rangle, |01\rangle, |10\rangle\}$ lies entirely inside the $0$-eigenspace of $\Pi_{11}$, `ccx` acts as the identity on all superpositions $\alpha|00\rangle + \beta|01\rangle + \gamma|10\rangle$ (`v2_data_purity_after_syndrome = 1.0`, `max_p11_leakage_v2 = 0.0`).
  4. Separate circuit copies (`build_xx_coherence_tomography_circuit`) are used whenever terminal $\langle X_0 X_1\rangle$ coherence tomography between $|01\rangle$ and $|10\rangle$ is desired.
- **Lean 4 Kernel Verification (`0 sorryAx`, zero axioms)**:
  - `pi11LeakageProjector_zero_iff_goldenMean_pair`
  - `xx_parity_maps_00_to_forbidden_11`
  - `ccxPi11SyndromeStep_preserves_goldenMean_subspace`

### Audit Point 4: History-Retained Subsystem Entropy vs. Bennett-Uncomputed Pure-State Bipartite Entanglement
- **Physical & Mathematical Diagnosis**:
  - When a $W$-cell Rule 30 circuit allocates a fresh $W$-qubit register for each time step $t = 0, \dots, T$ (`uncompute_history=False`), tracing out the history registers $0 \dots T-1$ leaves the final row $\rho_{AB}(T) = \operatorname{Tr}_{\text{history}} |\Psi\rangle\langle\Psi|$ mixed (`Tr(rho_AB^2) = 0.54774575 < 1`, `S(rho_AB) = 0.92997701` bits), so $S(\rho_A)$ reflects classical/entangled correlation with the history register (`I(A:B) = S(rho_A) = 0.92997701` bits).
- **Resolution in `IBMFez156CatcherV2` (`uncompute_history=True`)**:
  - Coherently uncomputes intermediate history rows back to $|00000\rangle$ using Bennett uncomputation (`bennettUncomputeStep_involution` in Lean 4) plus the injective row-2 signature on the active register.
  - Verified numerical comparison (`width = 5, steps = 2`):
    - **`history_retained` (`uncompute_history = False`)**:
      - $\operatorname{Tr}(\rho_{AB}^2) = 0.54774575$, $S(\rho_{AB}) = 0.92997701$ bits, $S(\rho_A) = S(\rho_B) = 0.92997701$ bits, $I(A:B) = 0.92997701$ bits (`is_genuine_pure_state_bipartite_entanglement = false`).
    - **`bennett_uncomputed` (`uncompute_history = True`)**:
      - $\operatorname{Tr}(\rho_{AB}^2) = 1.00000000$, $S(\rho_{AB}) = 0.00000000$ bits, $S(\rho_A) = S(\rho_B) = 0.92997701$ bits, $|S(\rho_A) - S(\rho_B)| = 0.0$, $I(A:B) = 2 S(\rho_A) = 1.85995401$ bits (`is_genuine_pure_state_bipartite_entanglement = true`).

### Audit Point 5: Live `ibm_fez` Heron Coupling Map (`176` Undirected Couplers / `352` Directed Arcs) & Accurate Hardware Timing
- **Coupling Map Clarity**:
  - Live `ibm_fez` (`IBM_HERON_156_COUPLING_MAP_v1` in [`ibm_heron_156_coupling_map.json`](file:///c:/Users/walla/source/repos/vessel-production/SoftwareSystemModel/qiskit_circuits/ibm_heron_156_coupling_map.json)): **`176` undirected physical couplers = `352` directed coupling arcs** (`156` qubits, `max_degree = 3`, `avg_degree = 2.256`).
  - Synthetic heavy-hex (`v1` [`HeavyHex156Topology`](file:///c:/Users/walla/source/repos/vessel-production/backend/internal/neural/ibm_fez_156_catcher.py)): **`167` undirected couplers (`155` linear backbone + `12` bridges) = `334` directed coupling arcs**.
  - Verified in Lean 4 via `heron156LiveTopology_coupler_identities`.
- **Realistic Heron r2/r3 Execution Timing (`estimate_heron_execution_timing`)**:
  - Uses Heron r2 calibration parameters (`cz = 48.0 ns`, `sx/x = 24.0 ns`, `readout + reset = 1.5 us`, `rep_delay = 250.0 us`, `T2_median = 112.6 us`):
    - `z_basis_projector`: `12` CZs, `1.584 us` unitary duration (`1.41%` of `T2`), `3.084 us` per-shot circuit duration, `1.0366 s` total QPU wall time for `4096` shots.
    - `rzz_gauss_penalty`: `24` CZs, `2.304 us` unitary duration (`2.05%` of `T2`), `3.804 us` per-shot circuit duration, `1.0396 s` total QPU wall time for `4096` shots.
    - `nondestructive_ccx_pi11`: `84` CZs, `8.208 us` unitary duration (`7.29%` of `T2`), `9.708 us` per-shot circuit duration, `1.0638 s` total QPU wall time for `4096` shots.
