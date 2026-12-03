#!/bin/sh
set -eu
lab=../mathlib-project
LEAN_PATH="$lab/.lake/build/lib/lean"
for pkg in "$lab"/.lake/packages/*; do
    if [ -d "$pkg/.lake/build/lib/lean" ]; then
        LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
    fi
done
export LEAN_PATH
export TMPDIR="$PWD"
# The elan toolchain directory encodes '/' as '--' and ':' as '---'.
toolchain=$(sed 's|/|--|g; s|:|---|g' "$lab/lean-toolchain")
exec "$HOME/.elan/toolchains/$toolchain/bin/lean" -j 1 -M 2500 "${1:-ScalarCertificate.lean}"
