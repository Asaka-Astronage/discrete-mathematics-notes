#!/bin/sh
set -eu
lab=../mathlib-project
lp="$lab/.lake/build/lib/lean"
for dir in "$lab"/.lake/packages/*/.lake/build/lib/lean; do
    lp="$lp:$dir"
done
version=$(cat "$lab/lean-toolchain")
if [ "$#" -eq 0 ]; then
    set -- Reduction.lean Fourier.lean Characteristic.lean Bounds.lean
fi
for source in "$@"; do
    LEAN_PATH="$lp" LEAN_NUM_THREADS=1 TMPDIR="$PWD" elan run "$version" lean -j1 -M2400 "$source"
done
