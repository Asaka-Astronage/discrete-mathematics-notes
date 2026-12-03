"""Cross-check the source examples without external packages."""
from fractions import Fraction
from math import isqrt, prod


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def direct(n, ell):
    total = count = 0
    for d in range(1, isqrt(n) + 1):
        if n % d:
            continue
        for k in ({d, n // d}):
            if all(a >= ell for a in factor(k).values()):
                total += k
                count += 1
    return total, count


def local(p, a, ell):
    return 1 + sum(p**j for j in range(ell, a + 1))


def check(n, ell, expected):
    via_divisors, count = direct(n, ell)
    via_product = prod(local(p, a, ell) for p, a in factor(n).items())
    assert via_divisors == via_product == expected, (n, ell, via_divisors, via_product, expected)
    return count


if __name__ == "__main__":
    check(12, 1, 28)
    check(12, 2, 5)
    for ell in range(2, 16):
        check(6, ell, 1)
    checks = {2: [1, 1, 1, 5, 1, 1, 1, 13], 3: [1, 1, 1, 1, 1, 1, 1, 9]}
    for ell, row in checks.items():
        for n, s in enumerate(row, 1):
            check(n, ell, s)
    for n, ell, s in [(144, 2, 290), (216, 3, 252), (256, 2, 509), (256, 3, 505)]:
        check(n, ell, s)
    n = (3 * 5 * 7 * 11) ** 3
    s = 37 * 151 * 393 * 1453
    count = check(n, 2, s)
    assert s > 2 * n
    print(f"Remark 3.4: n={n}, divisors={count}, sigma={s}, 2n={2*n}, A={Fraction(s,n)}")
    for ell in range(1, 9):
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            for a in range(1, 19):
                s = local(p, a, ell)
                assert s < 2 * p**a
                if p % 2:
                    assert (s % 2 == 0) == (a >= ell and (a - ell) % 2 == 0)
    print("All exact reference checks passed.")
