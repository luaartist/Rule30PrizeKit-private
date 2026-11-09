# Per-Qubit Cloning Design - Logistically Sound Post-Prototype
Date: 2026-04-09

## Readiness Assessment
**Logistically Sound: YES**
- Prototype validates core loop: TPH vary → ternary flip → VLIW gates (H/CNOT) → GPU statevec → SQL log → fidelity >0.95.
- BitNet ternary ready ([modeling_bitnet_ternary.py](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/modeling_bitnet_ternary.py)): TPH input → ternary weights, no NLP (custom RoPE from routers bypass tokenizer/generation).
- Scale feasible: 64 qubits via Tensor Network approx (Quimb/ITensor), Ray for distributed clones.

## Architecture (Mermaid)
```mermaid
graph TD
    A[TPH Model tph_model_k8s.pth] --> B[Per-Qubit BitNet Controller]
    B --> C[Custom RoPE Coords vliw_5d_router]
    C --> D[Ternary Weights [-1,0,1]]
    D --> E[VLIW Gate Seq H/CNOT]
    E --> F[Individual Statevec 2^8=256 dim]
    F --> G[Clone Orchestrator Ray Cluster]
    G --> H[SQL Pipeline Workers]
    H --> I[Qiskit Fidelity Validator]
    I --> J[Mutagen Feedback Loop]
```

## Components
1. **Per-Qubit Clone**:
   - Statevec: torch.complex64 cuda, 256 dim (8 qubits base, TN for 64).
   - BitNet TPH Controller: modeling_bitnet_ternary BitLinear, input TPH 5D → ternary bias for gates.
   - Bypass NLP: RoPE coords from task_aware_5d_router → BitNet forward (no tokenizer.model/generation_config).

2. **Cloning Logic**:
   - Ray actor per qubit: `QubitClone(ray.actor, bitnet_model, statevec)`.
   - Parallel apply_gate_seq across clones.
   - Aggregate TPH correlation via SQL query.

3. **Scaling**:
   - 64 qubits: Quimb MPS/TN approx (bond_dim=16).
   - Distributed: Ray cluster (head + workers).

4. **Pseudocode**:
```python
import ray
from modeling_bitnet_ternary import TernaryBitNet
from constant_seq_prototype import apply_gate_seq

@ray.remote
class QubitClone:
    def __init__(self, qubit_id, bitnet, initial_state):
        self.qubit_id = qubit_id
        self.bitnet = bitnet
        self.state = initial_state.clone()

    def step(self, tph):
        ternary = self.bitnet(tph)['ternary_bias']
        gate_seq = vliw_router(ternary)
        self.state = apply_gate_seq(self.state, gate_seq)
        fidelity = qiskit_fidelity(gate_seq, self.state)
        return {'qubit': self.qubit_id, 'probs': self.state.abs()**2, 'fidelity': fidelity}

# Orchestrator
clones = [QubitClone.remote(i, bitnet, |0>) for i in range(64)]
futures = [clone.step.remote(tph) for clone in clones]
results = ray.get(futures)
```

## Logistics Check
| Aspect | Status | Notes |
|--------|--------|-------|
| BitNet NLP Bypass | ✅ | Custom RoPE → forward pass only |
| Per-Qubit Fill | ✅ | Independent statevec + TPH controller |
| Fidelity | >0.95 | Prototype proven |
| Scale | Feasible | TN + Ray |
| Dependencies | Ready | Torch/Quimb/Ray/SQLite |

## Roadmap
1. Implement QubitClone Ray actor.
2. TN approx for 64 qubits.
3. Test 64-clone run (fidelity avg >0.95).

**Ready for Implementation**