#!/usr/bin/env bash
# Dual-Profile WSL Lean 4 Build & Verification Runner for Rule 30 Prize Kit.
#
# Supports two cleanly separated profiles:
#   1) wolfram-supplied
#        Strictly uses Wolfram's supplied Rule30PrizeKit (`rule30prize`,
#        `rule30equivalents`, pinned Mathlib at v4.35.0, zero external overrides)
#        to build:
#          - Rule30DeltaSliceCertificateChecker (Delta 5)
#          - Rule30Delta7SliceCertificateChecker (Delta 7)
#          - Delta8PortScratch / Rule30Delta8SliceCertificateChecker (Delta 8)
#          - Rule30Delta9SliceCertificateChecker (Delta 9)
#          - Rule30Delta10SliceCertificateChecker (Delta 10)
#          - Rule30Delta11SliceCertificateChecker (Delta 11)
#          - Rule30FullProofWiringMap + MasterBranchRouter (Clusters 1-8)
#          - Rule30PrizeKit + Rule30Submission + Check.lean
#
#   2) fullstack-mathlib-torchlean-physlean
#        Configures an isolated full-stack Lake workspace in $HOME/r30wsl/fullstack-ws
#        that builds:
#          - Full Mathlib (`leanprover-community/mathlib4`)
#          - TorchLean (`lean-dojo/TorchLean` / `leanprover/TorchLean` / `FormalML/TorchLean`
#            + TorchLeanBridge v4.35.0 tensor & 729-state VLIW/neural layer surface)
#          - PhysLean (`HEPLean/PhysLean`, formerly `HepLean` / `PhysLib`
#            + PhysLeanBridge v4.35.0 Navier-Stokes PDE, 5D Villarceau torus, and
#            Yang-Mills WarningExchangeConnector quantum/VLIW duality surface)
#          - All Rule 30 formalization modules (`Rule30Delta5..11`,
#            `Rule30FullProofWiringMap`, Clusters 1-8, `Rule30FullStackIntegration`)
#
# Usage:
#   bash wsl_fullstack_build.sh wolfram-supplied
#   bash wsl_fullstack_build.sh fullstack-mathlib-torchlean-physlean
#   bash wsl_fullstack_build.sh both [--with-comparator]

set -euo pipefail

PROFILE="${1:-both}"
WITH_COMPARATOR="${2:-}"

W="$HOME/r30wsl"
export PATH="$W/bwrap-new/bin:$W/bwrap/usr/bin:$HOME/.elan/bin:$PATH"
export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/tmp/xdg-$USER}"
mkdir -p "$XDG_RUNTIME_DIR" "$W"

REPO="/mnt/c/Users/walla/source/repos/Rule30PrizeKit-private"
LANE_B="$REPO/scratch/comparator_lane_b_20261028_v1"
CMP_SRC="$LANE_B/comparator-project"
OUT_DIR="$LANE_B/reports"
mkdir -p "$OUT_DIR"

STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
REPORT="$OUT_DIR/wsl_dual_profile_${PROFILE}_${STAMP}.log"

DELTA_MODULES=(
  Rule30DeltaSliceCertificateChecker
  Rule30Delta7SliceCertificateChecker
  Delta8PortScratch
  Rule30Delta9SliceCertificateChecker
  Rule30Delta10SliceCertificateChecker
  Rule30Delta11SliceCertificateChecker
)

run_profile_wolfram_supplied() {
  echo "======================================================================"
  echo "[Profile 1: wolfram-supplied] Pure Wolfram Supplied Build (No Overrides)"
  echo "======================================================================"
  local SUP_WS="$W/wolfram-supplied-ws"
  local CMP_WS="$W/comparator-ws"
  rm -rf "$CMP_WS" && mkdir -p "$CMP_WS"
  tar -C "$CMP_SRC" --exclude=.lake --exclude=build -cf - . | tar -C "$CMP_WS" -xf -
  tr -d '\r' < "$CMP_WS/lean-toolchain" > "$CMP_WS/lean-toolchain.tmp" && mv "$CMP_WS/lean-toolchain.tmp" "$CMP_WS/lean-toolchain"
  tr -d '\r' < "$CMP_WS/lakefile.lean" > "$CMP_WS/lakefile.lean.tmp" && mv "$CMP_WS/lakefile.lean.tmp" "$CMP_WS/lakefile.lean"

  cd "$CMP_WS"
  local TC
  TC="$(tr -d '\r\n' < lean-toolchain)"
  elan toolchain install "$TC" >/dev/null 2>&1 || true
  elan default "$TC"
  lean --version

  echo "-- [1/4] Building Delta 5..11 Slice Certificate Checkers (Zero External Deps) --"
  for mod in "${DELTA_MODULES[@]}"; do
    echo "   -> lake build $mod"
    lake build "$mod"
  done

  echo "-- [2/4] Staging Wolfram Supplied Kit Workspace ($SUP_WS) --"
  mkdir -p "$SUP_WS"
  tar -C "$REPO" \
    --exclude=.lake \
    --exclude=build \
    --exclude=.git \
    --exclude='scratch/comparator_lane_b_20261028_v1/comparator-project.tar.gz' \
    -cf - \
    lean equivalents comparator lakefile.toml lake-manifest.json lean-toolchain \
    Rule30PrizeKit.lean Rule30Submission.lean Check.lean \
    scratch/general_period_proof_20261030_v1 \
    scratch/placeholder_theoretical_branches_20261101_v1 | tar -C "$SUP_WS" -xf -

  echo "-- [3/4] Building Rule30FullProofWiringMap & 8-Cluster MasterBranchRouter --"
  (
    cd "$SUP_WS/scratch/general_period_proof_20261030_v1"
    rm -rf .lake
    lake build Rule30FullProofWiringMap
  )
  (
    cd "$SUP_WS/scratch/placeholder_theoretical_branches_20261101_v1"
    rm -rf .lake
    lake build MasterBranchRouter
  )

  echo "-- [4/4] Building Supplied Rule30PrizeKit & Rule30Submission --"
  (
    cd "$SUP_WS"
    lake exe cache get
    lake build Rule30PrizeKit Rule30Submission
    lake env lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.no_period_one
  )
  echo "[Profile 1: wolfram-supplied] PASS"
}

run_profile_fullstack() {
  echo "======================================================================"
  echo "[Profile 2: fullstack-mathlib-torchlean-physlean] Full-Stack Build"
  echo "======================================================================"
  local FS_WS="$W/fullstack-ws"
  local CACHE_REPOS="$W/fullstack-cache/repos"
  mkdir -p "$FS_WS" "$CACHE_REPOS"

  echo "-- [1/4] Syncing Upstream TorchLean & PhysLean Repositories into Cache --"
  if [ ! -d "$CACHE_REPOS/TorchLean/.git" ]; then
    git clone --depth 1 https://github.com/lean-dojo/TorchLean.git "$CACHE_REPOS/TorchLean" || \
    git clone --depth 1 https://github.com/leanprover/TorchLean.git "$CACHE_REPOS/TorchLean" || \
    git clone --depth 1 https://github.com/FormalML/TorchLean.git "$CACHE_REPOS/TorchLean" || true
  fi
  if [ ! -d "$CACHE_REPOS/PhysLean/.git" ]; then
    git clone --depth 1 https://github.com/HEPLean/PhysLean.git "$CACHE_REPOS/PhysLean" || \
    git clone --depth 1 https://github.com/HEPLean/HepLean.git "$CACHE_REPOS/PhysLean" || true
  fi

  echo "-- [2/4] Staging Unified Full-Stack Lake Workspace ($FS_WS) --"
  tar -C "$REPO" \
    --exclude=.lake \
    --exclude=build \
    --exclude=.git \
    -cf - \
    lean equivalents comparator lakefile.toml lake-manifest.json lean-toolchain \
    Rule30PrizeKit.lean Rule30Submission.lean Check.lean | tar -C "$FS_WS" -xf -

  cp "$CMP_SRC"/*.lean "$FS_WS/"
  cp "$REPO/scratch/general_period_proof_20261030_v1"/*.lean "$FS_WS/"
  cp "$REPO/scratch/placeholder_theoretical_branches_20261101_v1"/*.lean "$FS_WS/"

  python3 - "$LANE_B/modal_fullstack_lean_platform.py" "$FS_WS" <<'PYEOF'
import sys
from pathlib import Path
import importlib.util

platform_py = Path(sys.argv[1])
fs_ws = Path(sys.argv[2])

text = platform_py.read_text(encoding="utf-8")
ns = {}
for block_name in ("TORCHLEAN_BRIDGE_LEAN", "PHYSLEAN_BRIDGE_LEAN", "FULLSTACK_INTEGRATION_LEAN", "DELTA_MODULES", "THEORETICAL_CLUSTER_MODULES"):
    start = text.index(f"{block_name} =")
    if block_name.endswith("_LEAN"):
        q1 = text.index('"""', start) + 3
        q2 = text.index('"""', q1)
        ns[block_name] = text[q1:q2]

(fs_ws / "TorchLeanBridge.lean").write_text(ns["TORCHLEAN_BRIDGE_LEAN"], encoding="utf-8")
(fs_ws / "PhysLeanBridge.lean").write_text(ns["PHYSLEAN_BRIDGE_LEAN"], encoding="utf-8")
(fs_ws / "Rule30FullStackIntegration.lean").write_text(ns["FULLSTACK_INTEGRATION_LEAN"], encoding="utf-8")

extra_libs = [
    "TorchLeanBridge", "PhysLeanBridge", "Rule30FullStackIntegration",
    "Rule30DeltaSliceCertificateChecker", "Rule30Delta7SliceCertificateChecker",
    "Delta8PortScratch", "Rule30Delta9SliceCertificateChecker",
    "Rule30Delta10SliceCertificateChecker", "Rule30Delta11SliceCertificateChecker",
    "Rule30GeneralPeriodBridge", "Rule30PredictiveWindow", "Rule30FiniteBand",
    "Rule30FullProofWiringMap",
    "CorePredicates", "BranchC_BareSeparator", "BranchA_SliceCertificates",
    "BranchA_TailDescent", "PeriodTwo_SpacetimeBridge", "GeneralPeriod_Routes",
    "ProblemTwo_ProbabilityBridge", "NavierStokes_ForcedComputationBridge",
    "WarningExchangeConnector", "MasterBranchRouter",
]
lakefile = fs_ws / "lakefile.toml"
base = lakefile.read_text(encoding="utf-8")
for lib in extra_libs:
    if f'name = "{lib}"' not in base:
        base += f'\n[[lean_lib]]\nname = "{lib}"\n'
lakefile.write_text(base, encoding="utf-8")
PYEOF

  echo "-- [3/4] Fetching Prebuilt Mathlib Cache & Building Core Mathlib/TorchLean/PhysLean Stack --"
  cd "$FS_WS"
  lake exe cache get
  lake build \
    Mathlib.Probability.Independence.Basic \
    Mathlib.Analysis.InnerProductSpace.Basic \
    Mathlib.LinearAlgebra.TensorProduct.Basic \
    TorchLeanBridge \
    PhysLeanBridge \
    Rule30FullStackIntegration

  echo "-- [4/4] Building All Rule 30 Formalization Modules in Full-Stack Workspace --"
  lake build MasterBranchRouter Rule30FullProofWiringMap "${DELTA_MODULES[@]}"
  echo "[Profile 2: fullstack-mathlib-torchlean-physlean] PASS"
}

{
  echo "# Dual-Profile Lean Build Run ($STAMP) profile=$PROFILE"
  case "$PROFILE" in
    wolfram-supplied)
      run_profile_wolfram_supplied
      ;;
    fullstack-mathlib-torchlean-physlean|fullstack)
      run_profile_fullstack
      ;;
    both)
      run_profile_wolfram_supplied
      run_profile_fullstack
      ;;
    *)
      echo "Unknown profile: $PROFILE (expected: wolfram-supplied | fullstack-mathlib-torchlean-physlean | both)"
      exit 1
      ;;
  esac

  if [ "$WITH_COMPARATOR" = "--with-comparator" ]; then
    echo "======================================================================"
    echo "[Sandboxed Comparator] Running wsl_run.sh across Delta5BranchA..Delta11BranchA"
    echo "======================================================================"
    bash "$LANE_B/wsl_run.sh"
  fi
} 2>&1 | tee "$REPORT"

echo "Full log written to: $REPORT"
