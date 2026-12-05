"""Entropy of all Sidon-set/interval sum fibres, grouped by exact integer size."""
from collections import Counter
from itertools import combinations_with_replacement
from math import fsum, log


def run(p, length):
    atoms = [2 * p * j + j**2 % p for j in range(p)]
    if p <= 101:
        sums = [a + b for a, b in combinations_with_replacement(atoms, 2)]
        assert len(set(sums)) == len(sums)
    changes = Counter(atoms)
    changes.subtract(x + length for x in atoms)
    multiplicities = Counter()
    previous = min(changes)
    size = 0
    for x in sorted(changes):
        if size:
            multiplicities[size] += x - previous
        size += changes[x]
        previous = x
    total = p * length
    assert size == 0 and sum(j * n for j, n in multiplicities.items()) == total
    lhs = fsum(n * j * (log(j) - (1 - 1/j) * log(2))
               for j, n in multiplicities.items()) / total
    rhs = fsum(n * j * log(total / j) for j, n in multiplicities.items()) / total
    return lhs, rhs - log(total) / 2


if __name__ == "__main__":
    for prime in (11, 31, 101, 499, 997, 4999):
        for multiplier in (0.25, 0.5, 1.0, 2.0):
            length = int(multiplier * 2 * prime**2)
            left, right = run(prime, length)
            print(prime, length, left, right, left - right)
