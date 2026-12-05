"""Enclose the three counterexamples by exact counting and rational bounds for log."""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


def entropy_terms(target, counts, factor):
    """Add factor times the normalized entropy to a linear combination of logs."""
    size = sum(counts.values())
    target[size] += factor
    for count, multiplicity in Counter(counts.values()).items():
        target[count] -= factor * Fraction(count * multiplicity, size)


@lru_cache(None)
def log_interval(n):
    # Decimal.ln is correctly rounded to nearest. Both neighbours enclose log(n).
    if n == 1:
        return Fraction(0), Fraction(0)
    with localcontext() as ctx:
        ctx.prec = 60
        x = Decimal(n).ln()
        return Fraction(x.next_minus()), Fraction(x.next_plus())


def enclose(terms):
    lower = upper = Fraction(0)
    for n, c in terms.items():
        if c:
            lo, hi = log_interval(n)
            lower += c * (lo if c > 0 else hi)
            upper += c * (hi if c > 0 else lo)
    return lower, upper


def certificate(first, second, modulus=None):
    def group(x):
        return x if modulus is None else x % modulus

    fibres = defaultdict(Counter)
    for x, y, a, b in product(enumerate(first), enumerate(second),
                              enumerate(first), enumerate(second)):
        s = group(x[0] - y[0] + a[0] - b[0])
        u, v = group(x[0] - y[0]), group(a[0] - y[0])
        fibres[s][u, v] += x[1] * y[1] * a[1] * b[1]

    total = (sum(first) * sum(second)) ** 2
    gap_terms, info_terms = Counter(), Counter()
    for joint in fibres.values():
        size = sum(joint.values())
        probability = Fraction(size, total)
        marginal, other, plus, minus = (Counter() for _ in range(4))
        for (u, v), count in joint.items():
            marginal[u] += count
            other[v] += count
            plus[group(u + v)] += count
            minus[group(u - v)] += count
        assert marginal == other
        independent = Counter()
        for u, v in product(marginal, repeat=2):
            independent[group(u + v)] += marginal[u] * marginal[v]
        entropy_terms(gap_terms, independent, probability)
        entropy_terms(gap_terms, plus, -probability / 2)
        entropy_terms(gap_terms, minus, -probability / 2)
        entropy_terms(info_terms, marginal, 2 * probability)
        entropy_terms(info_terms, joint, -probability)

    lo_b, hi_b = enclose(gap_terms)
    lo_j, hi_j = enclose(info_terms)
    assert lo_b > 0 and lo_j > 0
    return (lo_b - 2 * hi_j, hi_b - 2 * lo_j), (lo_b / hi_j, hi_b / lo_j)


def tilted(multiplier):
    return [comb(16, j) * (1 if j % 2 else multiplier) for j in range(17)]


if __name__ == "__main__":
    examples = [
        ("Z, tilted binomials", tilted(15), tilted(14), None, "0.00749985", "2.34706249"),
        ("F2, different inputs", [12, 1], [11, 1], 2, "0.01013641", "2.37356882"),
        ("F2, equal inputs", [9, 1], [9, 1], 2, "0.01283570", "2.39363912"),
    ]
    for name, first, second, modulus, gap, ratio in examples:
        delta, quot = certificate(first, second, modulus)
        assert Fraction(gap) < delta[0] <= delta[1] < Fraction(gap) + Fraction(1, 10**8)
        assert Fraction(ratio) < quot[0] <= quot[1]
        print(f"{name}: B - 2J > {gap}, B/J > {ratio}")
