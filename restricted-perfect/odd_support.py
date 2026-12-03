"""Exact interval search with unbounded odd primes, exponents, and ell."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod
from boxes import abundance


@lru_cache(maxsize=30000)
def next_prime(p):
    q = p + 2
    while any(q % d == 0 for d in range(3, isqrt(q) + 1, 2)):
        q += 2
    return q


def run(width, max_nodes=0, parity=False, grouped=False):
    counts = Counter()
    hits = []
    # Iterative stack: singleton/tail coordinates for ell and exponent offsets.
    ranks = range(width) if parity else [-1]
    stack = [((), (2,), (True,), 3, rank) for rank in ranks]
    while stack:
        ps, lo, tail, next_p, rank = stack.pop()
        counts["nodes"] += 1
        if max_nodes and counts["nodes"] > max_nodes:
            raise RuntimeError(f"node limit; remaining boxes: {len(stack)+1}")
        if grouped and len(ps) + 1 == width:
            from last_prime import solve_last
            solve_last(ps, lo, tail, next_p, rank, counts, hits, max_nodes)
            continue
        ell = lo[0]
        upper_ell = None if tail[0] else ell
        lower = prod(abundance(p, k, upper_ell) for p, k in zip(ps, lo[1:]))
        if lower >= 2:
            if lower == 2 and not tail[0] and len(ps) == width:
                hits.append((ps, lo))
            counts["above"] += 1
            continue
        upper = prod(abundance(p, None if t else k, ell) for p, k, t in zip(ps, lo[1:], tail[1:]))
        remaining = width - len(ps)
        # Later primes are strictly increasing. Their largest possible local
        # factors are approached at their smallest distinct bases.
        tail_bound = F(1)
        q = next_p
        for _ in range(remaining):
            tail_bound *= F(q, q - 1)
            q = next_prime(q)
        if upper * tail_bound <= 2:
            if upper * tail_bound == 2 and not remaining and not any(tail[1:]):
                hits.append((ps, lo))
            counts["below"] += 1
            continue
        widths = []
        if remaining:
            widths.append((tail_bound, -1))
        if tail[0]:
            widths.append((prod(abundance(p, k, ell) / abundance(p, k, None) for p, k in zip(ps, lo[1:])), 0))
        for i, (p, k) in enumerate(zip(ps, lo[1:]), 1):
            if tail[i]:
                widths.append((F(p, p-1) / abundance(p, k, upper_ell), i))
        _, axis = max(widths)
        if axis == -1:
            following = next_prime(next_p)
            stack.append((ps, lo, tail, following, rank))
            offset = int(parity and len(ps) != rank)
            new_lo = lo
            if parity and len(ps) == rank and next_p % 4 == 3 and ell % 2:
                if not tail[0]:
                    continue
                new_lo = (ell + 1, *lo[1:])
            stack.append((ps + (next_p,), new_lo + (offset,), tail + (True,), following, rank))
            counts["largest_prime_branched"] = max(counts["largest_prime_branched"], next_p)
        else:
            rest = list(lo)
            stride = 1
            if parity and axis == 0 and rank < len(ps) and ps[rank] % 4 == 3:
                stride = 2
            if parity and axis > 0:
                stride = 4 if axis == rank + 1 and ps[rank] % 4 == 1 else 2
            rest[axis] += stride
            fixed = list(tail)
            fixed[axis] = False
            stack.append((ps, tuple(rest), tail, next_p, rank))
            stack.append((ps, lo, tuple(fixed), next_p, rank))
    print(f"width={width} parity={parity} grouped={grouped} {dict(counts)} hits={hits}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("--max-nodes", type=int, default=0)
    parser.add_argument("--parity", action="store_true")
    parser.add_argument("--grouped", action="store_true")
    args = parser.parse_args()
    run(args.width, args.max_nodes, args.parity, args.grouped)
