#!/bin/sh
# Recreate tables under the workspace's .build/data directory, using one job.
set -eu
workdir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
last=${1:-10}
case "$last" in 7|8|9|10) ;; *) echo 'usage: sh run_search.sh [7|8|9|10]' >&2; exit 2 ;; esac
build="$workdir/.build"
data="$build/data"
python=python3
mkdir -p "$data"
export TMPDIR="$build" PYTHONDONTWRITEBYTECODE=1
clang++ -std=c++17 -O3 "$workdir/enumerate.cpp" -o "$build/enumerate"
clang++ -std=c++17 -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=signed-integer-overflow \
    "$workdir/search.cpp" -o "$build/search"
cd "$data"
date '+%F %T %Z'
"$build/enumerate" 7
"$python" -B "$workdir/reproduce.py" 7
n=1
while [ "$n" -le 7 ]; do
    "$build/search" values "$n"
    cmp "baseline$n.tsv" "gamma$n.tsv"
    "$build/search" edges "$n"
    n=$((n+1))
done
"$python" -B "$workdir/check_poset.py" 7
"$python" -B "$workdir/check_identity.py" 7
if [ "$last" -ge 8 ]; then "$build/enumerate" "$last" 8; fi
while [ "$n" -le "$last" ]; do
    "$build/search" values "$n"
    "$build/search" edges "$n"
    n=$((n+1))
done
if [ "$last" -eq 10 ]; then
    shasum -a 256 -c "$workdir/search.sha256"
    "$python" -B "$workdir/sample11.py" --rounds 16 --seed 412
fi
date '+%F %T %Z'
