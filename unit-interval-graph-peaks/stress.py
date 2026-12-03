"""Check selected height triples at large n with streaming integer coefficients."""

import argparse
from collections import defaultdict
from math import isqrt
from time import monotonic


def centers(length):
    root = isqrt(length)
    # Floor of L^(3/4); include both sides of the second-image cutoff.
    three_quarters = isqrt(isqrt(length ** 3))
    return sorted({h for h in (root // 4, root // 2, root, 2 * root,
                                three_quarters // 2, three_quarters,
                                length // 4 - 1, length // 4, length // 4 + 1,
                                length // 3, length // 2 - 1)
                   if 2 <= h and 2 * (h + 1) <= length})


def selected_counts(length, heights):
    # events[j] lists the signed multiplicity of [z^j]P^L in each query.
    events = defaultdict(dict)
    result = {}
    for f, s in (("M", 2), ("R", 1)):
        for h in heights:
            key = f, h
            result[key] = 0
            for period, sign in ((2 * h + s, 1), (2 * h + s + 2, -1)):
                for center in range(period, length + s + 1, period):
                    for distance, weight in ((-s, 1), (0, -2), (s, 1)):
                        j = length - (center + distance)
                        if j >= 0:
                            targets = events[j]
                            targets[key] = targets.get(key, 0) + sign * weight
    last = max(events)
    previous, value = 0, 1
    for j in range(last + 1):
        for key, weight in events.get(j, {}).items():
            if weight:
                result[key] += weight * value
        if j < last:
            previous, value = value, (
                (length - j) * value + (2 * length - j + 1) * previous
            ) // (j + 1)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    args = parser.parse_args()
    for n in args.n:
        if n < 20:
            parser.error("use n>=20")
        start = monotonic()
        hs = centers(n - 1)
        needed = {h + d for h in hs for d in (-1, 0, 1)}
        counts = selected_counts(n - 1, needed)
        for f in ("M", "R"):
            # The diagnostic is rounded downward on an integer scale.
            margins = []
            for h in hs:
                a, b, c = (counts[f, h + d] for d in (-1, 0, 1))
                assert min(a, b, c) > 0, (n, h, f)
                gap = b * b - a * c
                if gap < 0:
                    raise ArithmeticError((f, n, h + 1))
                margins.append((10**6 * n * gap // (a * c), h))
            print(f"n={n} family={f} checked_h={hs} "
                  f"min(floor(10^6*n*gap/(a*c)),h)={min(margins)}",
                  flush=True)
        print(f"PASS n={n} elapsed_s={monotonic() - start:.2f}", flush=True)


if __name__ == "__main__":
    main()
