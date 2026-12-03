"""Exact enumeration of (1.4). All standard-library, one process."""
import argparse
from collections import Counter
from itertools import accumulate
import json

# Table 2 from arXiv:2604.14639v1, rows l=1,...,20, columns a=1,...,10.
TABLE2 = [[0] * 10 for _ in range(5)] + [
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [12, 7, 10, 0, 0, 0, 0, 0, 0, 0],
    [13, 7, 10, 0, 0, 0, 0, 0, 0, 0],
    [16, 10, 15, 13, 15, 0, 0, 0, 0, 0],
    [19, 12, 15, 18, 21, 24, 28, 0, 0, 0],
    [20, 14, 20, 19, 21, 25, 28, 32, 35, 39],
    [24, 16, 20, 24, 28, 25, 29, 32, 36, 39],
    [27, 17, 25, 25, 28, 33, 37, 42, 46, 40],
    [30, 20, 25, 25, 29, 33, 38, 42, 47, 51],
    [31, 21, 30, 31, 35, 41, 46, 42, 47, 52],
    [35, 25, 30, 31, 36, 41, 46, 52, 57, 63],
    [39, 25, 35, 37, 42, 41, 47, 52, 58, 63],
    [42, 29, 35, 37, 43, 49, 55, 62, 68, 64],
]


def weighted_row(m, a):
    term = 1
    yield term
    for i in range(1, m + 1):
        term = term * (m + 1 - i) * a // i
        yield term


def maxima(nums, dens):
    best = [0]
    for r in range(1, len(nums)):
        old = best[0]
        delta = nums[r] * dens[old] - nums[old] * dens[r]
        if delta > 0:
            best = [r]
        elif delta == 0:
            best.append(r)
    return best


def row_shape(nums, dens):
    # The adjacent ratios are u/v. Their successive comparisons give LC.
    last_u = last_v = None
    descending = False
    unimodal = log_concave = True
    for r in range(1, len(nums)):
        u = nums[r] * dens[r - 1]
        v = nums[r - 1] * dens[r]
        if u > v and descending:
            unimodal = False
        descending |= u < v
        if last_u is not None and log_concave and u * last_v > v * last_u:
            log_concave = False
        last_u, last_v = u, v
    return unimodal, log_concave


def enumerate_rows(args):
    offsets = Counter()
    n_domain = n_tuples = n_lc_fail = table_cells = 0
    if args.paper:
        args.a_min, args.a_max = 1, 10
        args.l_min, args.l_max = 1, 20
        args.m_min, args.m_max = 1, 100
    for a in range(args.a_min, args.a_max + 1):
        for power in range(args.l_min, args.l_max + 1):
            denominators = [1]
            last_lc_fail = 0
            for m in range(1, args.m_max + 1):
                nums = list(accumulate(x ** power for x in weighted_row(m, a)))
                denominators.append(nums[-1])
                if m < args.m_min:
                    continue
                n_tuples += 1
                if args.paper:
                    unimodal, lc = row_shape(nums, denominators)
                    if not unimodal:
                        raise RuntimeError(f"Unimodality mismatch at {(m, power, a)}")
                    if not lc:
                        n_lc_fail += 1
                        last_lc_fail = m
                if m < 2:
                    continue
                n_domain += 1
                h = (a * m + a + 2) // (2 * a + 1)
                best = maxima(nums, denominators)
                if len(best) != 1 or abs(best[0] - h) > 1:
                    print(json.dumps(dict(m=m, l=power, a=a, h0=h, maxima=best)), flush=True)
                    if not args.paper:
                        return 1
                else:
                    offsets[best[0] - h] += 1
            if args.paper:
                expected = TABLE2[power - 1][a - 1]
                if expected != last_lc_fail:
                    raise RuntimeError(f"Table 2 mismatch at {(power, a)}: {last_lc_fail} != {expected}")
                table_cells += 1
    print(json.dumps(dict(a=[args.a_min, args.a_max], l=[args.l_min, args.l_max],
                          m=[args.m_min, args.m_max], rows=n_tuples, c_rows=n_domain,
                          c_failures=n_domain - sum(offsets.values()), offsets=offsets,
                          table2_cells=table_cells,
                          non_log_concave_rows=n_lc_fail if args.paper else None)))
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", action="store_true", help="match Section 4 and Table 2")
    for parameter, start, stop in [("a", 1, 15), ("l", 3, 40), ("m", 2, 180)]:
        parser.add_argument(f"--{parameter}-min", type=int, default=start)
        parser.add_argument(f"--{parameter}-max", type=int, default=stop)
    raise SystemExit(enumerate_rows(parser.parse_args()))
