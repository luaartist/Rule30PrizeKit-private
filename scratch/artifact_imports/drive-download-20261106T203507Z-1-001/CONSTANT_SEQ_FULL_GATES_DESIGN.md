# CONSTANT_SEQ_FULL_GATES_DESIGN.md
## Comprehensive Technical Design Specification for Full Gates Implementation

**Date:** April 9, 2026  
**Version:** 1.0  
**Author:** Roo (Architect Mode)  
**References:**  
- Existing prototype: [`constant_seq_prototype.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/constant_seq_prototype.py)  
- VLIW Router: [`vliw_5d_router.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/vliw_5d_router.py)  
- Task Router: [`task_aware_5d_router.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/task_aware_5d_router.py)  
- Mutagen: [`random_forest_mutagen.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/random_forest_mutagen.py)  
- BitNet Ternary: [`modeling_bitnet_ternary.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/modeling_bitnet_ternary.py)  
- Qiskit Validator: [`tesseract_qiskit_validator.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/tesseract_qiskit_validator.py)

### 1. High-Level Architecture

The system evolves the prototype into a full-scale quantum simulator with TPH-driven dynamics, VLIW scheduling, symbolic-to-GPU gates, and a real worker/SQL pipeline.

```mermaid
graph TD
    A[Constant Sequence<br/>|0⟩^n State<br/>n=8-16 qubits<br/>torch.complex64 GPU] --> B[Dynamics Engine<br/>TPH 5D Metrics Variation<br/>Ternary Flips [-1,0,1]<br/>BitNet TPH Prediction]
    B --> C[VLIW Scheduler<br/>BundleAware5DRouter<br/>H→Q_ALU, CNOT→Q_VALU<br/>Dynamic Bundles]
    C --> D[Symbolic Gate Gen<br/>SymPy Matrices → Torch GPU<br/>Correct Kron Embedding<br/>Hadamard/CNOT/Identity]
    D --> E[Gate Application Loop<br/>matmul(state, embedded_gate)<br/>20+ Variation Iters]
    E --> F[Worker Pipeline<br/>multiprocessing<br/>accelerate/neutral/halt lanes<br/>Ternary Decisions]
    F --> G[Persistent SQLite DB<br/>Log TPH/Gate Seq/Probs/Ternary<br/>Fidelity Metrics]
    H[Qiskit Validator<br/>Ideal Circuit Fidelity] -.-> E
    I[RandomForest Mutagen<br/>Reward Feedback Loop] -.-> B
```

**Key Flows:**
- TPH variations bias router for gate sequence selection.
- Ternary outputs drive worker lanes.
- Full feedback: Mutagen tunes TPH/router based on fidelity/rewards.

### 2. Components

#### State Management
- **Type:** `torch.Tensor` (complex64, device='cuda')
- **Init:** `state = torch.zeros(2**n, dtype=torch.complex64, device=device); state[0] = 1.0 + 0j`
- **Scale:** `NUM_QUBITS = 8` (256 dim), extensible to 16 (65k dim).

#### Gates
- **Single-Qubit (Hadamard):** SymPy `H = 1/sqrt(2) * [[1,1],[1,-1]]` → Torch.
- **Multi-Qubit (CNOT):** Full 4x4 matrix with control/target logic.
- **Embedding:** Position-specific Kronecker products (see Gaps).

#### Dynamics
- **TPH Variation:** Perturb 5D metrics (`{'alu':0.5, 'valu':0.5, ...}`) with Gaussian noise.
- **Ternary Flips:** Random [-1,0,1] on TPH/router outputs (10% prob).
- **BitNet Integration:** Use ternary model for TPH prediction from prior states.

#### VLIW Scheduler
- **Core:** [`BundleAware5DRouter`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/vliw_5d_router.py)
- **Mapping:** H → `Q_ALU`, CNOT → `Q_VALU`, add `Q_FLOW` for seq control.
- **Input:** Op counts from gate seq → `route_and_pack()` → priorities/bundles.

#### Symbolic GPU Gates
- **SymPy → Torch:** Matrix ops to GPU tensors.
- **Wolfram Proxy:** SymPy sufficient; optional WSTP for complex gates.

#### Pipeline
- **Workers:** `multiprocessing.Pool` for lanes:
  | Lane | Ternary Trigger | Behavior |
  |------|-----------------|----------|
  | accelerate | [1,...] | Full gate apply |
  | neutral | [0,...] | Identity gates |
  | halt | [-1,...] | Skip iteration |
- **SQLite:** Persistent `results.db` with tables: `tph_logs`, `gate_seqs`, `probs`, `ternary_decisions`.

### 3. Addressing Gaps

| Gap | Current Prototype | Full Design Fix |
|-----|-------------------|-----------------|
| Gate Embedding | Simplified kron (wrong pos) | `embed_gate(state_dim, gate_matrix, qubit_indices)`: `kron(I^{min}, gate, I^{max})` |
| TPH Feedback | No influence on gates | Varied TPH → router `priorities` → gate seq selection (e.g., more H if alu high) |
| Scale | 4 qubits, 10 iters | 8-16 qubits, 20+ iters; GPU batching |
| BitNet | Absent | TPH predict via ternary model forward pass |
| Qiskit | None | Fidelity check vs ideal circuit via Aer simulator |
| Pipeline/SQL | In-mem mock | Real threads + persistent DB |

**Correct Kron Example (Pseudocode):**
```python
def embed_single_qubit(gate: torch.Tensor, qubit: int, n_qubits: int) -> torch.Tensor:
    left = torch.eye(2**qubit, dtype=torch.complex64, device=device)
    right = torch.eye(2**(n_qubits - qubit - 1), dtype=torch.complex64, device=device)
    return torch.kron(torch.kron(left, gate), right)

def embed_cnot(ctrl: int, tgt: int, n_qubits: int) -> torch.Tensor:
    # Full construction: I^{ctrl} ⊗ CNOT ⊗ I^{n-ctrl-tgt-1} ⊗ I^{tgt gap}
    # Use qiskit-like logic or explicit 2^{n}x2^{n} matrix
    pass  # Detailed in impl
```

### 4. Data Flow, APIs, Pseudocode

**Main Loop Pseudocode:**
```python
def full_simulation(n_qubits=8, n_iters=20):
    state = init_state(n_qubits)
    db = init_sqlite('results.db')
    router = BundleAware5DRouter()
    bitnet = load_ternary_model()
    
    for iter in range(n_iters):
        tph = vary_tph(base_tph, bitnet.predict(prev_state))
        ternary = ternary_flip(tph)
        gate_seq = select_gates(router.route_and_pack(count_ops(ternary)))
        
        for gate in gate_seq:
            embedded = embed_gate(gate, positions)
            state = torch.matmul(embedded, state)
        
        probs = torch.abs(state)**2
        log_to_sql(db, tph, gate_seq, probs, ternary)
        
        fidelity = qiskit_validate(state)
        reward = compute_reward(fidelity)
        mutagen.absorb_reward_and_mutate(ternary, reward)
```

**APIs:**
- `vary_tph(base: Dict, bitnet_model) -> Dict`
- `router.route_and_pack(op_counts: Dict) -> Dict[priorities]`
- `apply_gate(state, gate, qubits) -> state`
- `worker_lane(ternary: List[int]) -> str`

### 5. Dependencies

| Package | Purpose | Version |
|---------|---------|---------|
| torch | GPU states/gates | >=2.0 |
| sympy | Symbolic matrices | latest |
| sqlite3 | Persistent logging | stdlib |
| multiprocessing | Worker lanes | stdlib |
| qiskit | Fidelity validation | >=1.0 |
| scikit-learn | RandomForestMutagen | latest |
| Existing: | Routers, BitNet, Mutagen | iter_006 files |

### 6. Testing/Validation

- **Unit:** Gate embedding fidelity (unitary check: `U^\dagger U = I`).
- **Integration:** Full sim vs Qiskit Aer (fidelity >0.99).
- **Metrics:**
  | Metric | Target | Computation |
  |--------|--------|-------------|
  | Fidelity | >0.99 | `|⟨ψ_sim \| ψ_ideal⟩|^2` |
  | TPH Impact | Var reduction | Pre/post mutagen rewards |
  | Fill Factor | >0.8 | Router output |
- **Perf:** 20 iters/8 qubits <1s on A100.

**Validator Hook:** Integrate [`tesseract_qiskit_validator.py`](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/tesseract_qiskit_validator.py).

### 7. Implementation Roadmap

**Phased Approach:**

1. **Phase 1: Full Gates (1-2 days)**
   - Correct kron embedding.
   - Scale to 8 qubits.
   - SymPy→Torch pipeline.

2. **Phase 2: Dynamics Feedback (1 day)**
   - TPH → router biases.
   - Ternary integration.
   - Mutagen loop.

3. **Phase 3: Pipeline & SQL (1 day)**
   - Multiprocessing workers.
   - Persistent DB schema/queries.

4. **Phase 4: Integrations & Validate (1-2 days)**
   - BitNet TPH predict.
   - Qiskit fidelity.
   - 20+ iters benchmarking.

**Total:** ~1 week. Start with Phase 1 in Code mode.

**Next:** Switch to 💻 Code mode for implementation.