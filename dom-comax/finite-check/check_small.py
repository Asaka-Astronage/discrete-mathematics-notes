"""Finite arithmetic in the proof, independent of the polynomial search."""
from math import comb, gcd


def main():
    cases = []
    checked = 0
    for n in range(2, 64):
        u = sum(gcd(n, a) == 1 for a in range(n))
        m = n - u
        if u >= 4 and comb(u + 1, 2) >= 2 * m:
            continue
        low = [comb(n, k) - comb(m, k) for k in range(n + 1)]
        high = [comb(n, k) - comb(m - 1, k) for k in range(n + 1)]
        margins = [low[k]**2 - high[k-1] * high[k+1] for k in range(1, n)]
        if min(margins) <= 0:
            raise ArithmeticError((n, margins))
        cases.append(n)
        checked += len(margins)
        print(n, u, m, min(margins), min(margins[1:], default=None))
    assert cases == [2, 3, 4, 6, 10, 12, 18, 30]
    print(f"{len(cases)} exceptional moduli, {checked} strictly positive margins")


if __name__ == "__main__":
    main()
