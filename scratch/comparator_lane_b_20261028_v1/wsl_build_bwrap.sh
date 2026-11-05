#!/usr/bin/env bash
# Build a modern bubblewrap (>=0.8, has --clearenv) into the user's home. Run as root for build deps only.
set -euo pipefail
apt-get update -qq
DEBIAN_FRONTEND=noninteractive apt-get install -y -qq meson ninja-build libcap-dev pkg-config xz-utils curl >/dev/null
U=walla; H=/home/$U/r30wsl; mkdir -p "$H/src" && cd "$H/src"
curl -sSL -o bwrap.tar.xz https://github.com/containers/bubblewrap/releases/download/v0.8.0/bubblewrap-0.8.0.tar.xz
tar xf bwrap.tar.xz && cd bubblewrap-0.8.0
meson setup _b --prefix="$H/bwrap-new" -Dman=disabled -Dbash_completion=disabled -Dzsh_completion=disabled -Dselinux=disabled -Dtests=false >/dev/null
ninja -C _b >/dev/null && ninja -C _b install >/dev/null
chown -R $U:$U "$H"
"$H/bwrap-new/bin/bwrap" --version
