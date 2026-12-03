"""Exact search for height log-concavity. See SETUP.md for the image formula."""

import argparse
from time import monotonic


def central_row(length):
    """T[k] = [z^(length+k)] (1+z+z^2)^length, k=0,...,length."""
    edge_to_center = [1]
    previous, value = 0, 1
    for j in range(length):
        numerator = (length - j) * value + (2 * length - j + 1) * previous
        previous, value = value, numerator // (j + 1)
        edge_to_center.append(value)
    return edge_to_center[::-1]


def advance(t):
    """Add one free walk step; symmetry supplies the negative index."""
    pad = t + [0, 0]
    return [a + b + c for a, b, c in zip([pad[1]] + t, pad, pad[1:])]


def height_row(t, family):
    length = len(t) - 1
    s = 2 if family == "M" else 1
    pad = t + [0] * (2 * s + 1)
    # Only indices p,2p,... are queried, and p>=s+2.
    curvature = [0] * s + [a + c - 2 * b for a, b, c in
                             zip(pad, pad[s:], pad[2 * s:])]
    previous_tail = pad[0] - pad[s]  # bound at h=-1 is zero
    counts = []
    for h in range(length // 2 + 1):
        period = 2 * h + 2 + s
        tail = sum(curvature[period::period])
        counts.append(previous_tail - tail)
        previous_tail = tail
    assert previous_tail == 0 and sum(counts) == pad[0] - pad[s]
    return counts


def check(family, n, row):
    """Compare integer products. Avoid very large products using rigorous bounds."""
    if min(row) < 0:
        raise ArithmeticError((family, n, "negative count"))
    # Values lie in [u*2^e, (u+1)*2^e). Cheap strict certificates.
    parts = []
    for x in row:
        shift = max(x.bit_length() - 50, 0)
        parts.append((x >> shift, shift))
    for h in range(1, len(row) - 1):
        (a, i), (b, j), (c, k) = parts[h - 1:h + 2]
        exp = 2 * j - i - k
        lower, upper = b * b, (a + 1) * (c + 1)
        if exp >= 0:
            certified = lower << exp >= upper
        else:
            certified = lower >= upper << -exp
        if not certified and row[h] ** 2 < row[h - 1] * row[h + 1]:
            raise ArithmeticError((family, n, h + 1, row[h - 1:h + 2]))
    # j=1 has zero constant term. A zero polynomial has no internal degree.
    return len(row) - 1 if row[-1] else 0


def check_rows(ns, consecutive):
    start = monotonic()
    tests = 0
    t = None
    for n in ns:
        if n == 0:
            continue  # the two constant polynomials 1 and 0
        t = advance(t) if consecutive and t is not None else central_row(n - 1)
        for family in ("M", "R"):
            tests += check(family, n, height_row(t, family))
        if n % 500 == 0 or not consecutive or n == ns[-1]:
            print(f"n={n} tests_both={tests} elapsed_s={monotonic() - start:.2f}",
                  flush=True)
    print(f"PASS n={ns[0]}..{ns[-1]} rows={len(ns)} both families; "
          f"internal inequalities={tests}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--through", type=int)
    group.add_argument("--rows", type=int, nargs="+")
    group.add_argument("--cross-check", type=int, metavar="N")
    parser.add_argument("--start", type=int, default=0)
    args = parser.parse_args()
    if args.cross_check is not None:
        from reproduce import matrix_rows
        for f in ("M", "R"):
            reference = matrix_rows(f, args.cross_check)
            t = [1]
            for n in range(1, args.cross_check + 1):
                assert t == central_row(n - 1)
                row = [0] + height_row(t, f)
                assert row == reference[n] or (not any(row) and not any(reference[n]))
                t = advance(t)
        print(f"PASS both families: all image coefficients agree with strip DP "
              f"at 1<=n<={args.cross_check}")
    elif args.through is not None:
        if not 0 <= args.start <= args.through:
            parser.error("expected 0 <= start <= through")
        check_rows(range(args.start, args.through + 1), True)
    else:
        if min(args.rows) < 0:
            parser.error("expected nonnegative n")
        check_rows(args.rows, False)


if __name__ == "__main__":
    main()
