"""Exact witnesses for the collision triangle and two-point energy inequalities."""
from collections import defaultdict
from fractions import Fraction as F
from operator import sub, xor


def difference(x, y, operation):
    law = defaultdict(F)
    for a, p in x.items():
        for b, q in y.items():
            law[operation(a, b)] += p * q
    return dict(law)


def collision(law):
    return sum(p * p for p in law.values())


def two_point_energy(operation):
    law = {0: F(1, 2), 1: F(1, 2)}
    rho = difference(law, law, operation)
    # rho is symmetric, so the autocorrelation equals the convolution square.
    return collision(difference(rho, rho, operation)) * sum(p**4 for p in rho.values()) / collision(rho)**4


if __name__ == "__main__":
    x = {0: F(1, 2), 1: F(1, 2)}
    z = {0: F(1, 2), 2: F(1, 2)}
    y = {0: F(1, 2), 1: F(1, 4), 2: F(1, 4)}
    ratio = (collision(y) * collision(difference(x, z, xor))
             / (collision(difference(x, y, xor)) * collision(difference(y, z, xor))))
    assert ratio == F(24, 25)
    print("exponential of the triangle slack on F2^2 =", ratio)
    assert two_point_energy(sub) == F(35, 36)
    print("two-point energy on Z =", two_point_energy(sub))
    for m in range(2, 10):
        observed = two_point_energy(lambda a, b: (a - b) % m)
        expected = {2: F(1), 3: F(43, 36), 4: F(1)}.get(m, F(35, 36))
        assert observed == expected
        print(f"two-point energy on Z/{m}Z =", observed)
