# Dual-Profile Lean Build & Comparator Guide (`wolfram-supplied` vs `fullstack-mathlib-torchlean-physlean`)

This directory ([`scratch/comparator_lane_b_20261028_v1`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1)) provides both:
1. **Sandboxed `lake comparator` verification** across all six Branch A slice certificates ($\Delta \in \{5, 7, 8, 9, 10, 11\}$), and
2. **Dual-Profile Lean 4 Build Infrastructure** (on both **WSL** and **Modal**) so that the proof builds cleanly under Wolfram's exact supplied kit **and** under a full-stack `Mathlib` + `TorchLean` + `PhysLean` (`HepLean`/`PhysLib`) workspace.

---

## 1. Comparator Challenge Configs ($\Delta = 5, 7, 8, 9, 10, 11$)

All six Branch A slice certificate challenges live in [`comparator-project/ComparatorChallenges/`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges) and enforce:
- `permitted_axioms`: `["propext", "Quot.sound", "Classical.choice"]`
- `enable_nanoda`: `false`
- Fresh-checkout kernel export and replay (`lake comparator --config ...`) without overrides.

| Slice | Challenge Config | Challenge Module | Solution Module | Target Theorem |
| :--- | :--- | :--- | :--- | :--- |
| $\Delta = 5$ | [`Delta5BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta5BranchA.json) | `ComparatorChallenges.Delta5BranchAChallenge` | `Rule30DeltaSliceCertificateChecker` | `WolframRule30CertificateSoundness.delta5_branch_a_complete_exclusion` |
| $\Delta = 7$ | [`Delta7BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta7BranchA.json) | `ComparatorChallenges.Delta7BranchAChallenge` | `Rule30Delta7SliceCertificateChecker` | `WolframRule30CertificateSoundness.delta7_branch_a_complete_exclusion` |
| $\Delta = 8$ | [`Delta8BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta8BranchA.json) | `ComparatorChallenges.Delta8BranchAChallenge` | `Delta8PortScratch` | `WolframRule30CertificateSoundness.delta8_branch_a_complete_exclusion` |
| $\Delta = 9$ | [`Delta9BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta9BranchA.json) | `ComparatorChallenges.Delta9BranchAChallenge` | `Rule30Delta9SliceCertificateChecker` | `WolframRule30CertificateSoundness.delta9_branch_a_complete_exclusion` |
| $\Delta = 10$ | [`Delta10BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta10BranchA.json) | `ComparatorChallenges.Delta10BranchAChallenge` | `Rule30Delta10SliceCertificateChecker` | `WolframRule30CertificateSoundness.delta10_branch_a_complete_exclusion` |
| $\Delta = 11$ | [`Delta11BranchA.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project/ComparatorChallenges/Delta11BranchA.json) | `ComparatorChallenges.Delta11BranchAChallenge` | `Rule30Delta11SliceCertificateChecker` | `WolframRule30CertificateSoundness.delta11_branch_a_complete_exclusion` |

### Regenerating `comparator-project` and `comparator-project.tar.gz`

```powershell
python C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\make_project.py
```

### Running the Sandboxed Comparator in WSL (`bubblewrap`)

```bash
# Run all 6 slices (Delta5BranchA through Delta11BranchA):
bash /mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_run.sh

# Or run specific slice challenges:
bash /mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_run.sh Delta9BranchA Delta10BranchA Delta11BranchA
```

---

## 2. Dual-Profile Build Architecture

To ensure complete compatibility whether Wolfram's automated grading environment assumes **only the supplied `Rule30PrizeKit` build** or allows **full external formalization libraries (`Mathlib` + `TorchLean` + `PhysLean`)**, two strictly separated profiles are provided in [`modal_fullstack_lean_platform.py`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/modal_fullstack_lean_platform.py) and [`wsl_fullstack_build.sh`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_fullstack_build.sh):

### Profile 1: `wolfram-supplied` (Zero External Overrides)
- **Toolchain**: `leanprover/lean4:v4.35.0` (exact match to [`lean-toolchain`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/lean-toolchain)).
- **Dependencies**: Strictly Wolfram's supplied [`lakefile.toml`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/lakefile.toml) and [`lake-manifest.json`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/lake-manifest.json) (`rule30prize`, `rule30equivalents`, and `Mathlib` pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`).
- **Targets Verified**:
  - `Rule30DeltaSliceCertificateChecker` ($\Delta = 5$) through `Rule30Delta11SliceCertificateChecker` ($\Delta = 11$) — pure Lean 4 Core Prelude, zero external dependencies.
  - [`Rule30FullProofWiringMap.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/general_period_proof_20261030_v1/Rule30FullProofWiringMap.lean) and [`MasterBranchRouter.lean`](file:///C:/Users/walla/source/repos/Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1/MasterBranchRouter.lean) — depends only on `rule30prize`.
  - Official `Rule30PrizeKit`, `Rule30Submission`, and `Check.lean` audit.

### Profile 2: `fullstack-mathlib-torchlean-physlean` (Full Ecosystem Workspace)
- **Persistent Caching**:
  - On Modal: persistent volumes `rule30-lean-work` (`/work`) and `rule30-fullstack-cache` (`/cache`).
  - On WSL: persistent workspace `$HOME/r30wsl/fullstack-ws` and repository cache `$HOME/r30wsl/fullstack-cache/repos`.
- **Full-Stack Libraries Built**:
  1. **Full `Mathlib` (`leanprover-community/mathlib4`)**: Pre-cached via `lake exe cache get` + builds probability, inner-product space, and tensor-product targets.
  2. **`TorchLean` (`lean-dojo/TorchLean`, `leanprover/TorchLean`, `FormalML/TorchLean` + `TorchLeanBridge`)**: Tensor shape descriptors, affine linear and convolutional stencil layers, 729-state (`3^6 = 729`) triad qutrit/VLIW bias profiles, and left-permutive boolean stencil verification.
  3. **`PhysLean` (`HEPLean/PhysLean`, formerly `HepLean` / `PhysLib` + `PhysLeanBridge`)**: Discrete light-cone causality, 5D Villarceau/Clifford torus quartic factorization (`villarceau_quartic_factorization`), Beltrami convective neutralization (`beltrami_lamb_vector_zero`), and Yang-Mills `WarningExchangeConnector` integration.
  4. **Rule 30 Formalization Suite (`Rule30FullStackIntegration`)**: Joins `Mathlib`, `TorchLeanBridge`, `PhysLeanBridge`, `Rule30Prize`, `Rule30Equivalents`, `MasterBranchRouter` (Clusters 1–8), `Rule30FullProofWiringMap`, and `Rule30Delta5..11SliceCertificateChecker` in a single unified Lake build.

---

## 3. Commands Reference

### Modal Execution

```powershell
# Run Profile 1 (Wolfram Supplied Build + Comparator):
$env:PYTHONUTF8=1; modal run C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\modal_fullstack_lean_platform.py --profile wolfram-supplied --mode build

# Run Profile 2 (Full Mathlib + TorchLean + PhysLean Build):
$env:PYTHONUTF8=1; modal run C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\modal_fullstack_lean_platform.py --profile fullstack-mathlib-torchlean-physlean --mode build

# Run Both Profiles End-to-End:
$env:PYTHONUTF8=1; modal run C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\comparator_lane_b_20261028_v1\modal_fullstack_lean_platform.py --profile both --mode matrix
```

### WSL Execution

```bash
# Run Profile 1 (Wolfram Supplied Build):
bash /mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_fullstack_build.sh wolfram-supplied

# Run Profile 2 (Full Mathlib + TorchLean + PhysLean Build):
bash /mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_fullstack_build.sh fullstack-mathlib-torchlean-physlean

# Run Both Profiles + Sandboxed Comparator:
bash /mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/wsl_fullstack_build.sh both --with-comparator
```
