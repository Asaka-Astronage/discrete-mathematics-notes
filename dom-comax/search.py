"""Exact domination counts for the full co-maximal graph on Z/nZ."""

import argparse
from collections import Counter
from functools import cache
from math import comb, gcd, prod


EXAMPLES = (4, 6, 8, 9, 12, 15, 18, 25, 27, 30, 32, 36)


def primes_of(n):
    primes = []
    t = n
    p = 2
    while p * p <= t:
        if t % p == 0:
            primes.append(p)
            while t % p == 0:
                t //= p
        p += 1
    if t > 1:
        primes.append(t)
    return primes


def by_support(n):
    """Sum over the occupied proper nonempty supports. The full support is forced."""
    primes = primes_of(n)
    full = (1 << len(primes)) - 1
    lift = n // prod(primes)
    weights = [
        lift * prod(p - 1 for i, p in enumerate(primes) if not s & (1 << i))
        for s in range(full + 1)
    ]
    # Evaluating at this base encodes each coefficient in a separate binary block:
    # even the sum of *all* coefficients is at most 2**n.
    bits = n + 1
    base = 1 << bits
    units = weights[0]
    total = (1 + base) ** n - (1 + base) ** (n - units)
    proper = list(range(1, full))
    neighbours = [sum(1 << j for j, t in enumerate(proper) if not (s & t))
                  for s in proper]
    nonempty = [(1 + base) ** weights[s] - 1 for s in proper]
    all_proper = (1 << len(proper)) - 1
    # Recursive traversal carries the union of the neighbours of occupied blocks.
    def add(occupied, covered):
        if (occupied | covered) != all_proper:
            return 0
        shift = weights[full]
        term = 1
        while occupied:
            bit = occupied & -occupied
            i = bit.bit_length() - 1
            if covered & bit:
                term *= nonempty[i]
            else:
                shift += weights[proper[i]]
            occupied ^= bit
        return term << (bits * shift)

    def visit(i, occupied, covered):
        if i == len(proper):
            return add(occupied, covered)
        return (visit(i + 1, occupied, covered)
                + visit(i + 1, occupied | (1 << i), covered | neighbours[i]))

    unit_free = visit(0, 0, 0)
    total += unit_free
    return [(total >> (bits * k)) & (base - 1) for k in range(n + 1)]


def by_graph(n):
    """Count all vertex subsets by branching on vertices, using only closed neighbourhoods."""
    all_vertices = (1 << n) - 1
    closed = [sum(1 << b for b in range(n) if a == b or gcd(a, b, n) == 1)
              for a in range(n)]
    # Try vertices with full neighbourhood first, then the smallest neighbourhoods.
    closed.sort(key=lambda m: (m != all_vertices, m.bit_count()))
    suffix = [0] * (n + 1)
    for i in reversed(range(n)):
        suffix[i] = suffix[i + 1] | closed[i]

    @cache
    def count(i, missing):
        remaining = n - i
        if missing == 0:
            return tuple(comb(remaining, k) for k in range(remaining + 1))
        if missing & ~suffix[i]:
            return (0,) * (remaining + 1)
        skip = count(i + 1, missing)
        take = count(i + 1, missing & ~closed[i])
        return tuple(a + b for a, b in zip(skip + (0,), (0,) + take))

    row = list(count(0, all_vertices))
    count.cache_clear()
    return row


def inspect(n, row):
    if len(row) != n + 1 or row[0] != 0 or row[-1] != 1:
        raise ValueError(f"invalid coefficient row for n={n}")
    failed_lc = [k for k in range(1, n) if row[k] ** 2 < row[k - 1] * row[k + 1]]
    fell = False
    rises_after_fall = []
    for k in range(1, n + 1):
        if row[k] < row[k - 1]:
            fell = True
        if fell and row[k] > row[k - 1]:
            rises_after_fall.append(k)
    return failed_lc, rises_after_fall


def reproduce():
    for n in EXAMPLES:
        row = by_support(n)
        if by_graph(n) != row:
            raise ValueError(f"graph/support mismatch for n={n}")
        if n == 15 and row != [0, 8, 84, 429, 1346, 2997, 5004, 6435, 6435,
                                5005, 3003, 1365, 455, 105, 15, 1]:
            raise ValueError("Example 2.9 mismatch")
        if n == 32 and row != [comb(32, k) - comb(16, k) + int(k == 16)
                                for k in range(33)]:
            raise ValueError("Example 2.6 mismatch")
        if n == 30:
            core = [0, 0, 0, 72, 880, 5199, 19742, 54190, 113896, 189319,
                    253574, 276576, 246851, 180348, 107430, 51722, 19833, 5919,
                    1326, 210, 21, 1]
            if row != [comb(30, k) - comb(22, k) + (core[k - 1] if 1 <= k <= 22 else 0)
                       for k in range(31)]:
                raise ValueError("Example 2.11 mismatch")
        if inspect(n, row) != ([], []):
            raise ValueError(f"author's shape claim failed for n={n}")
        print(f"n={n}: OK; coefficients={row}")


def check_prior():
    # Lower count: hit the units. Upper count: hit the units or zero.
    checks = 0
    for n in range(2, 45):
        nonunits = sum(gcd(a, n) > 1 for a in range(n))
        lower = [comb(n, j) - comb(nonunits, j) for j in range(n + 1)]
        upper = [comb(n, j) - comb(nonunits - 1, j) for j in range(n + 1)]
        for k in range(1, n):
            if lower[k] ** 2 <= upper[k - 1] * upper[k + 1]:
                raise ValueError(f"finite bound failed at n={n}, k={k}")
            checks += 1
    print(f"prior proof: {checks} strict binomial comparisons passed")


def explore(numbers, crosscheck):
    counts = Counter()
    indices = 0
    issues = 0
    for n in numbers:
        if n < 2 or len(primes_of(n)) > 4:
            raise ValueError("explicit support enumeration is intended for n>=2 with <=4 primes")
        row = by_support(n)
        if n <= crosscheck and row != by_graph(n):
            raise ValueError(f"graph/support mismatch for n={n}")
        lc, rises = inspect(n, row)
        if lc or rises:
            issues += 1
            print(f"n={n}: LC violations={lc}, rises after a fall={rises}")
        counts[len(primes_of(n))] += 1
        indices += n - 1
    print(f"n checked={sum(counts.values())}, by number of distinct primes={dict(sorted(counts.items()))}")
    print(f"LC indices={indices}, n with LC or unimodality violations={issues}")
    return int(issues != 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--authors", action="store_true")
    group.add_argument("--prior", action="store_true")
    group.add_argument("--through", type=int)
    group.add_argument("--values", type=int, nargs="+")
    parser.add_argument("--graph-through", type=int, default=0)
    args = parser.parse_args()
    if args.authors:
        reproduce()
    elif args.prior:
        check_prior()
    else:
        numbers = args.values if args.values else range(2, args.through + 1)
        raise SystemExit(explore(numbers, args.graph_through))
