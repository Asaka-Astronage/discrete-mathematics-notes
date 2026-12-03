#!/bin/sh
set -eu
lab=../mathlib-project
toolchain=$(cat "$lab/lean-toolchain")
installed=$(printf '%s' "$toolchain" | sed -e 's|/|--|g' -e 's|:|---|g')
lean_bin="$HOME/.elan/toolchains/$installed/bin/lean"
build=$(mktemp -d "$PWD/.lean-check.XXXXXX")
trap 'rm -rf "$build"' EXIT
LEAN_PATH="$build:$lab/.lake/build/lib/lean"
for package in "$lab"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
export LEAN_PATH
export TMPDIR="$PWD"
"$lean_bin" -j1 -M3500 -o "$build/Boundary.olean" Boundary.lean
"$lean_bin" -j1 -M3500 PermutationRace.lean
"$lean_bin" -j1 -M3500 LocalBound.lean
