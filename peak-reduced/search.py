"""Exact one-row reflection formula for the two maximum-height distributions."""
import argparse
import json
import subprocess
from math import isqrt

from reproduce import actual_coefficients, transfer_rows


def trinomial(length):
    # edge[r] = [x^r](1+x+x^2)^length, from the logarithmic derivative.
    edge = [1]
    previous = 0
    current = 1
    for r in range(1, length + 1):
        previous, current = current, ((length - r + 1) * current + (2 * length - r + 2) * previous) // r
        edge.append(current)
    return edge[::-1] + [0] * 5


def reflection_row(length, d, free):
    total = free[0] - free[d]
    previous_tail = total
    # period 2h+2+d. Only k >= period are ever looked up.
    curvature = [0] * (length + d + 1)
    for k in range(2 + d, length + d + 1):
        curvature[k] = free[k - d] + free[k + d] - 2 * free[k]
    row = [0]
    for h in range(length // 2 + 1):
        period = 2 * h + 2 + d
        tail = sum(curvature[period::period])
        row.append(previous_tail - tail)
        previous_tail = tail
    if previous_tail != 0 or min(row) < 0 or sum(row) != total:
        raise ArithmeticError(f"invalid height distribution: {(length, d)}")
    return actual_coefficients(row)


def check_tilt(row, length):
    """Direct rational check of the strict, rescaled inequality in proof §4."""
    scale = 1 << 80
    checked = 0
    for h in range(1, (length + 2) // 3 + 1):
        if 25*h*h < 64*length:
            continue
        r = length - 2*h
        # The saddle satisfies a*rho^2 + b*rho - r = 0.
        a, b = 2*length-r, length-r
        den = 2*a*scale
        lo = isqrt((b*b + 4*a*r)*scale**2) - b*scale
        hi = lo + 1
        if lo <= 0:
            raise ArithmeticError("positive radius required")
        # lo/den <= rho < hi/den. Bound each neighbor term from above.
        mid = 2*row[h+1] * den**2 * lo**2
        sides = row[h] * hi**2 * lo**2 + row[h+2] * den**4
        if mid <= sides:
            raise ArithmeticError(f"strict tilt inequality uncertified at L={length}, h={h}")
        checked += 1
    return checked


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--from-n", type=int, default=0)
    p.add_argument("--to-n", type=int, default=600)
    p.add_argument("--crosscheck", action="store_true", help="compare every coefficient with strip transfer")
    p.add_argument("--native", metavar="EXECUTABLE", help="compare every coefficient with the GMP executable")
    p.add_argument("--check-tilt", action="store_true", help="also check the strict rescaling from proof §4")
    args = p.parse_args()
    if not 0 <= args.from_n <= args.to_n:
        p.error("require 0 <= from-n <= to-n")
    expected = {}
    if args.crosscheck:
        expected = {d: transfer_rows(args.to_n, d == 1) for d in (1, 2)}
    native = None
    if args.native and args.to_n:
        native = subprocess.Popen([args.native, str(max(args.from_n, 1)), str(args.to_n), "--rows"],
                                  stdout=subprocess.PIPE, text=True)
    counts = {"Motzkin": 0, "Riordan": 0}
    tilt_counts = dict.fromkeys(counts, 0)
    failures = []
    for n in range(args.from_n, args.to_n + 1):
        if n:
            free = trinomial(n - 1)
        for d, name in ((2, "Motzkin"), (1, "Riordan")):
            row = reflection_row(n - 1, d, free) if n else [int(d == 2)]
            if expected and row != actual_coefficients(expected[d][n]):
                raise ArithmeticError(f"coefficient mismatch at {name}, n={n}")
            if args.check_tilt and n > 0:
                tilt_counts[name] += check_tilt(row, n-1)
            if native and n:
                values = list(map(int, native.stdout.readline().split()))
                if values[:2] != [n, d] or actual_coefficients(values[2:]) != row:
                    raise ArithmeticError(f"GMP coefficient mismatch at {name}, n={n}")
            for j in range(1, len(row) - 1):
                counts[name] += 1
                if row[j] ** 2 < row[j - 1] * row[j + 1]:
                    failures.append([name, n, j])
    if native and (native.stdout.readline() or native.wait() != 0):
        raise ArithmeticError("unexpected GMP output or exit code")
    result = {"from_n": args.from_n, "to_n": args.to_n, "strip_crosscheck": args.crosscheck,
              "native_crosscheck": bool(native), "inequalities": counts, "failures": failures}
    if args.check_tilt:
        result["strict_rescaled_inequalities"] = tilt_counts
    print(json.dumps(result, indent=2))
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
