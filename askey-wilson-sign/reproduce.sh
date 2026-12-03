#!/bin/sh
# Run from any directory. All compilation and Python temporary files stay here.
set -eu
cd "$(dirname "$0")"
py=python3
export PYTHONDONTWRITEBYTECODE=1
mkdir -p .build
export TMPDIR="$PWD/.build"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
compile() {
    clang++ -std=c++17 -O2 -Wno-deprecated-literal-operator \
        -fmodules-cache-path="$PWD/.build/cache" \
        -I/opt/homebrew/include -L/opt/homebrew/lib projection.cpp \
        -lgmpxx -lgmp -o .build/projection
}
author() {
    "$py" search.py --n 1 2 3 4 5 6 --width 6
    "$py" dual_search.py --n 1 2 3 4 5 6 --width 6
    "$py" check_identities.py
    "$py" verify_rank2.py
}
boxes() {
    "$py" search.py --n 1 --min-width 7 --width 28
    "$py" search.py --n 2 3 --min-width 7 --width 12
    "$py" search.py --n 2 3 --min-width 13 --width 20
    "$py" search.py --n 2 --min-width 21 --width 28
    "$py" search.py --n 4 5 6 --min-width 7 --width 10
    "$py" search.py --n 4 5 --min-width 11 --width 14
    "$py" search.py --n 6 --min-width 11 --width 13
    "$py" search.py --n 7 8 --width 6
    "$py" search.py --n 7 8 --min-width 7 --width 8
    "$py" search.py --n 7 8 --min-width 9 --width 10
    "$py" search.py --n 9 10 --width 5
    "$py" search.py --n 9 10 --min-width 6 --width 7
    "$py" search.py --n 11 12 --width 4
    "$py" dual_search.py --n 13 14 15 16 --width 3
    "$py" dual_search.py --n 13 14 15 16 17 18 19 20 --width 4
    "$py" dual_search.py --n 11 12 --width 6
    compile
    "$py" block_box.py --n 3 --width 28 --baseline 20
    "$py" block_box.py --n 4 --width 20 --baseline 14
    "$py" block_box.py --n 9 --width 10 --baseline 7
    "$py" block_box.py --n 10 --width 10 --baseline 7
}
structured() {
    "$py" probe.py
    "$py" slices.py --N 50 --rank 7 --trials 35 --cap 2 --q 2 5
    compile
    "$py" project.py --joint --N 18 --rank 4 --degree 12 --window 3
    "$py" project.py --joint --N 24 --rank 5 --degree 18 --window 6
    "$py" project.py --N 27 --rank 6 --trials 16 \
        --params 0 0 1 1 --params 1 4 2 1 --params 6 0 1 3
    "$py" project.py --N 42 --rank 7 --trials 35 \
        --params 0 0 1 1 --params 0 5 1 1 --params 2 7 1 2
    "$py" project.py --N 36 --rank 7 --trials 30 \
        --params -7 3 2 1 --params -18 0 3 1 --params -25 6 2 1
    "$py" project.py --separate-a --N 30 --rank 5 --trials 20 --degree 35 --params 1 6 1 1
    "$py" - <<'PY'
from project import check
from search import flag
from slices import denominator

cases=[(5,31),(9,29),(13,27)]
check(cases,None,None,1,1)
for rows in cases:
    value,signs=flag(rows,1)
    assert sorted(value.den.elements())==sorted(denominator(rows))
    assert sum(map(bool,signs))==1
    print(rows, "uniform")
PY
}
case "${1:-author}" in
    author) author ;;
    boxes) boxes ;;
    structured) structured ;;
    build) compile ;;
    *) echo "usage: sh reproduce.sh [author|boxes|structured|build]" >&2; exit 2 ;;
esac
