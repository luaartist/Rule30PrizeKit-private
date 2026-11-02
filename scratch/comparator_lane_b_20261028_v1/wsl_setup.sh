#!/usr/bin/env bash
# Rootless WSL setup for the SANDBOXED comparator run (no sudo needed).
set -euo pipefail
W=$HOME/r30wsl
mkdir -p "$W/bwrap" && cd "$W"

# 1) bubblewrap without root: download the .deb and unpack it locally
if [ ! -x "$W/bwrap/usr/bin/bwrap" ]; then
  (cd "$W/bwrap" && apt-get download bubblewrap && dpkg -x bubblewrap_*.deb . )
fi
export PATH="$W/bwrap/usr/bin:$HOME/.elan/bin:$PATH"
bwrap --version || true

# 2) elan + Lean pinned to the project's toolchain
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
fi

# 3) fresh project copy (CRLF-safe toolchain file, no .lake)
SRC=/mnt/c/Users/walla/source/repos/Rule30PrizeKit-private/scratch/comparator_lane_b_20261028_v1/comparator-project
rm -rf "$W/project" && mkdir -p "$W/project"
tar -C "$SRC" --exclude=.lake --exclude=build -cf - . | tar -C "$W/project" -xf -
tr -d '\r' < "$W/project/lean-toolchain" > "$W/project/lean-toolchain.tmp" && mv "$W/project/lean-toolchain.tmp" "$W/project/lean-toolchain"
for f in "$W"/project/ComparatorChallenges/*.json "$W"/project/lakefile.lean; do tr -d '\r' < "$f" > "$f.tmp" && mv "$f.tmp" "$f"; done
cd "$W/project"
TC=$(tr -d '\r\n' < lean-toolchain)
elan toolchain install "$TC" && elan default "$TC"
lean --version

# 4) can bwrap actually sandbox here?
if bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc true; then echo "BWRAP_SANDBOX_OK"; else echo "BWRAP_SANDBOX_FAILED"; fi
