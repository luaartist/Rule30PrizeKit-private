#!/usr/bin/env bash
# Sandboxed (bubblewrap) comparator run for Delta 5..11 in WSL. Records mode explicitly.
set -uo pipefail
W=$HOME/r30wsl
export PATH="$W/bwrap-new/bin:$W/bwrap/usr/bin:$HOME/.elan/bin:$PATH"
export XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/tmp/xdg-$USER}; mkdir -p "$XDG_RUNTIME_DIR"
SRC=/mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project
OUT=/mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/reports
mkdir -p "$OUT" "$W/project"
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
REP="$OUT/wsl_sandboxed_$STAMP.txt"

DEFAULT_TARGETS=(
  Delta5BranchA
  Delta7BranchA
  Delta8BranchA
  Delta9BranchA
  Delta10BranchA
  Delta11BranchA
)
if [ "$#" -gt 0 ]; then
  TARGETS=("$@")
else
  TARGETS=("${DEFAULT_TARGETS[@]}")
fi

{
echo "# WSL sandboxed comparator $STAMP"
lean --version
bwrap --version
uname -r

# Sync latest comparator-project sources & configs (without pre-built .lake)
tar -C "$SRC" --exclude=.lake --exclude=build -cf - . | tar -C "$W/project" -xf -
tr -d '\r' < "$W/project/lean-toolchain" > "$W/project/lean-toolchain.tmp" && mv "$W/project/lean-toolchain.tmp" "$W/project/lean-toolchain"
for f in "$W"/project/ComparatorChallenges/*.json "$W"/project/lakefile.lean; do
  [ -f "$f" ] && tr -d '\r' < "$f" > "$f.tmp" && mv "$f.tmp" "$f"
done

cd "$W/project"
if [ ! -f lake-manifest.json ]; then
  echo "-- generating lake-manifest.json via one-off lake update/build, then stripping .lake --"
  lake update 2>&1 | tail -5 || lake build Rule30DeltaSliceCertificateChecker 2>&1 | tail -3
  rm -rf .lake
fi

for D in "${TARGETS[@]}"; do
  if [ ! -f "ComparatorChallenges/$D.json" ]; then
    echo "SKIP $D (ComparatorChallenges/$D.json not found)"
    continue
  fi
  echo
  echo "== $D (sandboxed, no --inadvisably-no-sandbox) =="
  s=$(date +%s)
  lake comparator --config "ComparatorChallenges/$D.json" 2>&1 | tail -25
  rc=${PIPESTATUS[0]}; e=$(date +%s)
  echo "RESULT $D exit=$rc elapsed=$((e-s))s sandboxed=yes"
done
} 2>&1 | tee "$REP"
echo "report: $REP"
