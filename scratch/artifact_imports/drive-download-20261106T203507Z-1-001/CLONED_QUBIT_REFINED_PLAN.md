# Refined Architectural Plan for Per-Qubit Cloning
Date: 2026-04-09
Review Log: [GROK_REVIEW_CLONED_QUBIT.log](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/GROK_REVIEW_CLONED_QUBIT.log)

## Review Summary
**What Works**: Architecture sound, prototype stable, BitNet bypass ready, Ray/TN scaling feasible.
**What Doesn't**: Low fidelity (0.108 avg), state accumulation, randomness, mock BitNet, no per-qubit isolation.
**Fix Priority**: BitNet hook, state reset, determinism.

## Refinements for Larger System Integration
### 1. Fidelity Stabilization (Immediate)
- **State Reset**: Reset state to |0> per iteration/clone (no accumulation).
- **BitNet Hook**: Replace mock priorities with `TernaryBitNet(tph)['ternary_bias']` → gate seq.
- **Seed RNG**: Fixed seeds for reproducibility.
- **Qubit Order**: Big-endian kron to match Qiskit.

### 2. Per-Qubit Cloning (Core)
- **Ray Actor**:
```python
@ray.remote
class QubitClone:
    def __init__(self, qubit_id, bitnet):
        self.qubit_id = qubit_id
        self.bitnet = bitnet
        self.state = torch.zeros(256, dtype=torch.complex64, device='cuda')  # 8 qubits
        self.state[0] = 1.0 + 0j

    def step(self, tph):
        ternary = self.bitnet(tph)['ternary_bias']
        gate_seq = vliw_router(ternary)
        self.state = apply_gate_seq(self.state, gate_seq)  # Reset before?
        fid = qiskit_fidelity(gate_seq, self.state.abs()**2)
        return {'id': self.qubit_id, 'fid': fid, 'probs': self.state.abs()**2}
```
- **Orchestrator**: Ray head launches 64 clones, aggregates fids/TPH corr.

### 3. Larger System Verifications (Go/Red-Green)
- **Go Tests**: Go backend API ([Backend_Go_API_Audit.md](workspace/vessel-production/broker/docs/Backend_Go_API_Audit.md)) endpoints for clone status/fidelity.
  - Green: `go test -v ./broker/api` → POST /qubit/clone, GET /fidelity/avg.
  - Red-Green-Refactor: TDD for SQL query (TPH corr >0.8).
- **CapnProto IPC**: Zero-copy fidelity results to broker ([CapnProto_IPC_Audit.md](workspace/vessel-production/broker/docs/CapnProto_IPC_Audit.md)).
- **Heron Streaming**: Real-time clone metrics ([Heron_Fix_Report.md](workspace/vessel-production/broker/docs/Heron_Fix_Report.md)).

### 4. Scaling & TN
- Quimb MPS for 64 qubits (bond_dim=16).
- Ray cluster: head + MI300X workers.

### 5. Roadmap
1. Code BitNet hook + reset (code mode).
2. 100 iter test (avg fid >0.95).
3. Ray 64-clone prototype.
4. Go API integration.
5. CHANGELOG update.

**Logistically Sound: YES** - Fixes address review; connects to broker Go/CapnProto/Heron.