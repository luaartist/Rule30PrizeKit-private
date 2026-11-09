# Cloned Qubit Architecture Refinements
Date: 2026-04-09
Review: [GROK_REVIEW_CLONED_QUBIT.log](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/GROK_REVIEW_CLONED_QUBIT.log)
Refined Plan: [CLONED_QUBIT_REFINED_PLAN.md](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/CLONED_QUBIT_REFINED_PLAN.md)

## Larger System Integration
**Broker/Go Backend**: Go API ([Backend_Go_API_Audit.md](workspace/vessel-production/broker/docs/Backend_Go_API_Audit.md)) for clone lifecycle (POST /qubit/clone, GET /fidelity/{id}).
- **Red-Green TDD**: Go tests for endpoints (go test -v ./broker/api).
  - Red: Fail on low fidelity (<0.95).
  - Green: Pass with BitNet hook/reset.
  - Refactor: CapnProto IPC ([CapnProto_IPC_Audit.md](workspace/vessel-production/broker/docs/CapnProto_IPC_Audit.md)) for zero-copy fidelity.
- **Heron Streaming**: Real-time metrics ([Heron_Fix_Report.md](workspace/vessel-production/broker/docs/Heron_Fix_Report.md)).

## Key Fixes from Review
1. **BitNet Hook**:
   - `priorities = bitnet(tph)['ternary_bias']` → gate seq.
2. **State Reset**: `state = torch.zeros(...)` per iter/clone.
3. **Seed RNG**: Fixed for determinism.
4. **Qubit Order**: Big-endian kron.
5. **Per-Qubit**: Ray actors, TN for 64.

## Mermaid: Full System Flow
```mermaid
graph LR
    A[Go API Broker] --> B[Ray Head Orchestrator]
    B --> C[QubitClone Actors x64]
    C --> D[BitNet TPH Controller]
    D --> E[VLIW Router RoPE]
    E --> F[Ternary Gates H/CNOT]
    F --> G[TN Statevec Quimb MPS]
    G --> H[Qiskit Fidelity]
    H --> I[SQL Logs]
    I --> J[Mutagen RF Feedback]
    J --> D
    I --> K[Heron Stream Go Red-Green Tests]
```

## Verification (Go Red-Green)
```go
// broker/api/qubit_test.go
func TestCloneFidelity(t *testing.T) {
    resp := postClone(t)
    assert.Gt(t, resp.Fidelity, 0.95)
    // Green: Pass
}
```

**Next**: Code fixes → Ray impl → Go integration.

**Status**: Logistically sound with refinements.