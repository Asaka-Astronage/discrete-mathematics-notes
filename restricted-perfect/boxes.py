"""Rational interval proof on a specified full support. None denotes infinity."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

from chains import primes_upto


@lru_cache(maxsize=100000)
def abundance(p, k, ell):
    if k is None:
        return F(p, p - 1)
    return F(p**(k+1)-1, (p-1)*p**k) + (F(1, p**(ell+k)) if ell is not None else 0)


def solve(support, ell, vary, depth_limit):
    counts = Counter()
    hits, undecided = [], []
    # Each coordinate is a singleton or an inclusive lower-bounded tail.
    # The first coordinate is ell. The others are k_i = a_i - ell.
    def visit(lo, tail, depth):
        counts["nodes"] += 1
        lower = prod(abundance(p, k, None if tail[0] else lo[0]) for p, k in zip(support, lo[1:]))
        upper = prod(abundance(p, None if move else k, lo[0]) for p, k, move in zip(support, lo[1:], tail[1:]))
        if lower >= 2:
            if lower == 2 and not tail[0]:
                hits.append((lo[0], lo[1:]))
            counts["above"] += 1
            return
        if upper <= 2:
            if upper == 2 and not any(tail[1:]):
                hits.append((lo[0], lo[1:]))
            counts["below"] += 1
            return
        if depth >= depth_limit:
            undecided.append((lo, tail))
            return
        # Split the axis with the largest multiplicative endpoint variation.
        widths = []
        if tail[0]:
            widths.append((prod(abundance(p, k, lo[0]) / abundance(p, k, None) for p, k in zip(support, lo[1:])), 0))
        for i, (p, k) in enumerate(zip(support, lo[1:]), 1):
            if tail[i]:
                widths.append((F(p, p-1) / abundance(p, k, None if tail[0] else lo[0]), i))
        _, axis = max(widths)
        # Split into a lower endpoint and the remainder (consecutive integers).
        fixed = list(tail)
        fixed[axis] = False
        visit(lo, tuple(fixed), depth + 1)
        rest = list(lo)
        rest[axis] += 1
        visit(tuple(rest), tail, depth + 1)

    visit((ell,) + (0,) * len(support), (vary,) + (True,) * len(support), 0)
    return counts, hits, undecided


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes", nargs="+", type=int)
    parser.add_argument("--pool", type=int)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--ell", type=int, default=2)
    parser.add_argument("--vary-ell", action="store_true")
    parser.add_argument("--depth", type=int, default=80)
    args = parser.parse_args()
    cases = [tuple(args.primes)] if args.primes else combinations(primes_upto(args.pool), args.width)
    totals = Counter()
    for support in cases:
        counts, hits, undecided = solve(support, args.ell, args.vary_ell, args.depth)
        totals.update(counts)
        totals.update({"supports": 1, "hits": len(hits), "undecided": len(undecided)})
        if args.primes or hits or undecided:
            print(f"{support} {dict(counts)} hits={hits} open={len(undecided)}", flush=True)
            if undecided:
                print("first open box:", undecided[0], flush=True)
    print("TOTAL", dict(totals))
