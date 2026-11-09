# Full System Integration Plan for Cloned Qubit Architecture
Date: 2026-04-09
Reviews: [GROK_REVIEW_CLONED_QUBIT.log](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/GROK_REVIEW_CLONED_QUBIT.log), [CLONED_QUBIT_REFINED_PLAN.md](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/CLONED_QUBIT_REFINED_PLAN.md)

## Overview
Integrate cloned qubit prototype into vessel-production broker ecosystem:
- **Go Backend**: API endpoints for clone management/verification.
- **CapnProto IPC**: Zero-copy fidelity/TPH data.
- **Heron Streaming**: Real-time metrics.
- **Red-Green TDD**: Go tests for fidelity >0.95.

## Mermaid: System Flow
```mermaid
graph TB
    A[Go Broker API] --> B[CapnProto IPC]
    B --> C[Ray Head]
    C --> D[QubitClone Actors x64]
    D --> E[BitNet TPH Controller]
    E --> F[VLIW Router]
    F --> G[TN Statevec]
    G --> H[Qiskit Fidelity]
    H --> I[SQL Logs]
    I --> J[Heron Stream]
    J --> K[Go Tests Red-Green]
    K --> L[Mutagen Feedback]
```

## Fixes from Review (Implemented in Prototype)
1. **State Reset**: Per-iter |0> reset.
2. **BitNet Hook**: `ternary_bias = bitnet(tph)`.
3. **Seed RNG**: Determinism.
4. **Qubit Order**: Big-endian.

## Go Red-Green Verification
```go
// broker/api/qubit_clone_test.go
func TestCloneFidelity(t *testing.T) {
    resp := api.PostClone(t, TPHInput{})
    assert.Gt(t, resp.AvgFidelity, 0.95, "Fidelity too low")
    assert.Gt(t, resp.TPHCorr, 0.8, "Poor TPH correlation")
    // Green: Pass
}
```

## Integration Steps
1. **Code Fixes**: BitNet hook in prototype.
2. **Ray Prototype**: 64 clones.
3. **Go API**: Endpoints + TDD.
4. **CapnProto/Heron**: IPC/streaming.
5. **Benchmark**: Fidelity >0.95, corr >0.8.

**Status**: Ready for code impl.