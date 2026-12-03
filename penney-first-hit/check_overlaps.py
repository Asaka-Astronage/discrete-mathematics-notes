"""Recompute the local-overlap bound exactly, independently of first-hit DP."""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod


def overlap(u, v, d):
    """Number of total orders of two length-k windows whose starts differ by d."""
    shared1, shared2 = u[d:], v[:-d]
    if sorted(range(len(shared1)), key=shared1.__getitem__) != sorted(
            range(len(shared2)), key=shared2.__getitem__):
        return 0
    k = len(u)
    cuts1 = (0, *sorted(shared1), k + 1)
    cuts2 = (0, *sorted(shared2), k + 1)
    gaps1 = [y-x-1 for x, y in zip(cuts1, cuts1[1:])]
    gaps2 = [y-x-1 for x, y in zip(cuts2, cuts2[1:])]
    return prod(comb(x+y, x) for x, y in zip(gaps1, gaps2))


def estimates(k):
    weights = [Fraction(factorial(k+1), factorial(k+d)) for d in range(k)]
    theta = 1 - Fraction(3*(k-1), factorial(k))
    error = Fraction(2*(k+1), factorial(k))
    uniform = sum(weights[d] * comb(2*d, d) *
                  (Fraction(3, 2) if d == k-1 else 1) for d in range(2, k))
    print(f'k={k} uniform penalty={(uniform+error)/theta}')
    worst = None
    exceptions = []
    for a in permutations(range(1, k+1)):
        b = a[-1:] + a[:-1]
        lead = overlap(a,a,1) + overlap(b,a,1) - overlap(a,b,1) - overlap(b,b,1)
        assert 1 <= lead <= 3
        counts = [overlap(a,b,d) + overlap(b,b,d) for d in range(2, k)]
        penalty = (sum(x*y for x, y in zip(counts, weights[2:])) + error) / theta
        margin = lead - penalty
        assert margin > 0
        item = (margin, a)
        worst = item if worst is None else min(worst, item)
        if lead == 1 and a < tuple(k+1-x for x in a):
            exceptions.append((a, counts, penalty))
    print(f'  min normalized lower bound={worst[0]} at {worst[1]}')
    for a, counts, penalty in exceptions:
        print(f'  lead=1: {a}, overlaps={counts}, penalty={penalty}')


if __name__ == '__main__':
    for length in (5, 6, 7):
        estimates(length)
