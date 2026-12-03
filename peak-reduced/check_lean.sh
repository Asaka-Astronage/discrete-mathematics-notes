#!/bin/sh
set -eu
lab=../mathlib-project
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean"
mkdir -p .build
export TMPDIR="$PWD/.build"
LEAN_PATH="$lab/.lake/build/lib/lean"
for path in "$lab"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
export LEAN_PATH
"$toolchain" --version
"$toolchain" -j1 ProofChecks.lean
printf '%s\n' 'ProofChecks.lean passed'
"$toolchain" -j1 SpectralGrid.lean
printf '%s\n' 'SpectralGrid.lean passed'
