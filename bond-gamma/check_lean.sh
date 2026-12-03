#!/bin/sh
set -eu
workdir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$workdir"
root=../mathlib-project
toolchain=$(cat "$root/lean-toolchain")
search_path=
for directory in "$root"/.lake/packages/*/.lake/build/lib/lean; do
    if [ -d "$directory" ]; then search_path="${search_path:+$search_path:}$directory"; fi
done
mkdir -p .build
export LEAN_PATH="$PWD/.build:$search_path" TMPDIR="$PWD/.build" LEAN_NUM_THREADS=1
run_lean() {
    lean "+$toolchain" -j 1 -M 2600 -DwarningAsError=true "$@"
}
if [ "$#" -gt 0 ]; then
    run_lean "$@"
    exit
fi
for module in Formal GraphProof Positivity; do
    run_lean -o ".build/$module.olean" "$module.lean"
done
run_lean Conjecture.lean
