# Refined Cloned Qubit Integration Plan
Date: 2026-04-09
Grok Review: [GROK_REVIEW_CLONED_QUBIT.log](workspace/vessel-production/Prologue/05_Scripts/governance_tokens/iter_006/GROK_REVIEW_CLONED_QUBIT.log)

## Critical Fixes from Review
1. **BitNet Hook**: Integrate real ternary pred.
2. **State Reset**: Per-iter |0> to avoid accumulation.
3. **Determinism**: RNG seed.
4. **Qubit Order**: Big-endian.
5. **Per-Qubit**: Ray actors.

## Larger System Connections
### Go Backend ([Backend_Go_API_Audit.md](workspace/vessel-production/broker/docs/Backend_Go_API_Audit.md))
- Endpoints: POST /qubit/clone, GET /fidelity/avg, POST /tph/update.
- CapnProto IPC ([CapnProto_IPC_Audit.md](workspace/vessel-production/broker/docs/CapnProto_IPC_Audit.md)): Zero-copy state/fidelity.

### Red-Green TDD (Go)
```
Red: Test fails (fid <0.95)
Green: BitNet hook + reset passes
Refactor: Ray + Heron
```

### Heron Streaming ([Heron_Fix_Report.md](workspace/vessel-production/broker/docs/Heron_Fix_Report.md))
- Real-time TPH/fid metrics to broker.

## Implementation Roadmap
1. **Code Fixes** (code mode): BitNet, reset, seed.
2. **Ray Prototype** (code): 64 clones.
3. **Go API** (new_task code): Endpoints + tests.
4. **Benchmark**: Fid >0.95, corr >0.8.

**Logistically Sound**: Yes, with fixes.