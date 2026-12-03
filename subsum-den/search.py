"""Exact integer checks for the ordinary BBFM denominator (Python stdlib)."""

import argparse
from operator import add


EXCEPTIONS = {3, 5, 6, 7}


def direct(n, cap=None):
    """Proposition 3.8(a), optionally computed modulo x**(cap+1)."""
    coeff = [1]
    for i in range(1, n + 1 if cap is None else min(n, cap) + 1):
        for _ in range((n // i).bit_length()):
            length = len(coeff) + i
            if cap is not None:
                length = min(length, cap + 1)
            coeff.extend([0] * (length - len(coeff)))
            for j in range(length - 1, i - 1, -1):
                coeff[j] += coeff[j - i]
    return coeff


def reproduce():
    failures = {}
    for n in range(1, 33):
        c = direct(n)
        degree = sum(i * (n // i).bit_length() for i in range(1, n + 1))
        if len(c) != degree + 1 or c != c[::-1] or sum(c) != 1 << (2*n - n.bit_count()):
            raise ArithmeticError(("degree, symmetry or mass", n))
        bad = [j for j in range(1, degree) if c[j]**2 < c[j-1]*c[j+1]]
        if bad:
            failures[n] = bad
            j = bad[0]
            print(f"n={n} D={degree} bad={bad} first triple={c[j-1:j+2]}"
                  f" delta={c[j]**2-c[j-1]*c[j+1]}")
    if failures.keys() != EXCEPTIONS:
        raise ArithmeticError(failures)
    print("n=1..32: exactly the four stated exceptions")


def base_case(last):
    """All indices, both halves, using unbounded integers and full products."""
    c = [1]
    checked = 0
    negatives = 0
    equalities = 0
    for n in range(1, last+1):
        i = n
        while True:
            c = list(map(add, c+[0]*i, [0]*i+c))
            if i % 2:
                break
            i //= 2
        if c != c[::-1] or sum(c) != 1 << (2*n-n.bit_count()):
            raise ArithmeticError(("full coefficient invariant", n))
        if n <= 32 and c != direct(n):
            raise ArithmeticError(("direct product mismatch", n))
        bad = False
        for j in range(1, len(c)-1):
            a, b, d = c[j-1], c[j], c[j+1]
            lhs, rhs = b*b, a*d
            if lhs < rhs:
                negatives += 1
                bad = True
                if n not in EXCEPTIONS:
                    raise ArithmeticError(("base", n, j, a, b, d))
            elif lhs == rhs:
                equalities += 1
                if n >= 8:
                    raise ArithmeticError(("strict base", n, j))
        if bad != (n in EXCEPTIONS):
            raise ArithmeticError(("exception classification", n))
        checked += len(c)-2
    print(f"base n=1..{last}: indices={checked}, negative={negatives}, equality={equalities}")


def block_edges(first_n, last_j):
    """Finite edge certificate, including all later n by exact stabilization."""
    cap = last_j+1
    c = [1]+[0]*cap
    checked = 0
    for n in range(1, 8*cap+1):
        first_changed = cap+2
        # Row d acquires precisely one factor when d divides n.
        for d in (1,2,4,8):
            if n % d or n//d > cap:
                continue
            i = n//d
            c[i:] = map(add, c[i:], c[:-i])
            first_changed = min(first_changed, i)
        if n < first_n:
            continue
        if n == first_n and c[-1] == 0:
            raise ArithmeticError("insufficient degree at start")
        first_j = 1 if n == first_n else max(1, first_changed-1)
        for j in range(first_j, last_j+1):
            a, b, d = c[j-1], c[j], c[j+1]
            if b*b <= a*d:
                raise ArithmeticError(("block edge", n, j, a, b, d))
            checked += 1
    print(f"block n={first_n}..{8*cap}, 1<=j<={last_j}: changed tests={checked}, all strict")
    print(f"n>{8*cap}: all coefficients through degree {cap} have stabilized.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["reproduce","finite"])
    args = p.parse_args()
    if args.mode == "reproduce":
        reproduce()
    else:
        base_case(512)
        block_edges(513, 4096)
