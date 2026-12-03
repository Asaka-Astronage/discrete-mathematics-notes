"""Prove no ties for each requested odd weight, for all rows and powers.

Needs the through-one-million result for weights >= 2 and the estimates
in FIXED_WEIGHTS.md. All operations on the remaining finite search are exact.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd, isqrt
import json

M_CHECKED = 1_000_000


def smallest_prime(a):
    for p in range(3, isqrt(a) + 1, 2):
        if a % p == 0:
            return p
    return a


def valuation(n, p):
    h = 0
    while n % p == 0:
        h += 1
        n //= p
    return h


def inverse_tolerance(a, exponent):
    b = a + 1
    if exponent >= 2 * b:
        return 100
    center = Fraction(exponent - 1, 2) + Fraction(exponent * (2*a + 1), b * (b**exponent - 1))
    # Distance from center to the (larger) lattice exponent/b * Z.
    shifted = center * b / exponent
    remainder = shifted % 1
    gap = min(remainder, 1 - remainder) * exponent / b
    if not gap:
        raise ArithmeticError("unexpected resonance")
    return max(100, (10 * gap.denominator + gap.numerator - 1) // gap.numerator)


def power_bound(a, p):
    b = a + 1
    degree = 16 * (p - 1)
    # At/above degree+1 the factor ((l+1)/l)^(degree+1) is < e < p.
    L = max(2*b, degree + 1)
    def excluded(exponent):
        return p**exponent > exponent * (100000 * b * exponent)**degree
    if excluded(L):
        return L
    upper = 2*L
    while not excluded(upper):
        upper *= 2
    while upper - L > 1:
        middle = (L + upper) // 2
        if excluded(middle):
            upper = middle
        else:
            L = middle
    return upper


@lru_cache(maxsize=30000)
def initial_roots(p, residue):
    return tuple(r for r in range(2, p) if pow(r, residue, p) == pow(r-1, residue, p))


def truncated_difference(n, a, exponent, p, precision, step_order):
    # F=(D_n-D_{n-1})/a^l; low-degree terms suffice mod p^precision.
    mod = p**precision
    depth = (precision - 1) // step_order + 1
    diff = pow(n, exponent, mod) - pow(n-1, exponent, mod)
    if depth == 1:
        return diff % mod
    t = pow(a, exponent, mod)
    term_power = t
    if depth >= 6 and n.bit_length()*depth > 10000:
        # Modulo depth! * p^precision, division of a falling product by
        # i! still gives the exact binomial coefficient modulo p^precision.
        enlarged = factorial(depth)*mod
        top, prev, denom = n % enlarged, (n-1) % enlarged, 1
        for i in range(2, depth+1):
            denom *= i
            top = top*((n-i+1) % enlarged) % enlarged
            prev = prev*((n-i) % enlarged) % enlarged
            diff += term_power*(pow(top//denom, exponent, mod)-pow(prev//denom, exponent, mod))
            term_power = term_power*t % mod
        return diff % mod
    for i in range(2, depth + 1):
        diff += term_power * (pow(comb(n,i), exponent, mod) -
                              pow(comb(n-1,i), exponent, mod))
        term_power = term_power * t % mod
    return diff % mod


def exclude_roots(a, p, exponent, roots, lower_s, upper_s, counts, *, block_lift=False):
    h = valuation(exponent, p)
    step_order = valuation(a, p) * exponent
    for initial in roots:
        # Mod p, the derivative of the first term divided by p^h is nonzero.
        derivative = ((exponent // (p**h)) *
                      (pow(initial, exponent-1, p) - pow(initial-1, exponent-1, p))) % p
        inverse = pow(derivative, -1, p)
        root, modulus, k = initial, p, 1
        while root <= upper_s:
            if modulus > upper_s and root < lower_s:
                break
            gain = k-h if block_lift and k >= max(12, 2*h+1) else 1
            precision = k + h + gain
            if precision > step_order * (lower_s - 1):
                raise ArithmeticError("precision exceeds tie necessity at lower endpoint")
            value = truncated_difference(root, a, exponent, p, precision, step_order)
            base = modulus * p**h
            if value % base:
                break
            step_modulus = p**gain
            slope_inverse = inverse
            if gain > 1:
                shifted = truncated_difference(root+modulus, a, exponent, p, precision, step_order)
                if (shifted-value) % base:
                    raise ArithmeticError("invalid block derivative")
                slope = (shifted-value)//base
                slope_inverse = pow(slope, -1, step_modulus)
            digit = -(value // base) * slope_inverse % step_modulus
            root += digit * modulus
            modulus *= step_modulus
            k += gain
            if not block_lift and k > 6000:
                raise ArithmeticError(f"unresolved lift {(a, p, exponent, root)}")
        counts["root_classes_excluded"] += 1
        counts["max_lift_digits"] = max(counts["max_lift_digits"], k)


def check_weight(a):
    p = smallest_prime(a)
    L = power_bound(a, p)
    counts = Counter()
    lower = a * (M_CHECKED + 2) // (2*a + 1) + 1
    for exponent in range(4, L):
        if gcd(exponent, p - 1) == 1:
            continue
        roots = initial_roots(p, exponent % (p-1))
        inv = inverse_tolerance(a, exponent)
        upper = (1000 * (a + 1) * exponent * inv)**16
        if p**exponent > exponent * upper**(p - 1):
            continue
        counts["powers_lifted"] += 1
        exclude_roots(a, p, exponent, roots, lower, upper, counts)
    return dict(a=a, p=p, power_cutoff=L, **counts)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--a-min", type=int, default=3)
    cli.add_argument("--a-max", type=int, default=15)
    args = cli.parse_args()
    if not 3 <= args.a_min <= args.a_max:
        cli.error("require 3 <= a-min <= a-max")
    for a in range(args.a_min | 1, args.a_max + 1, 2):
        print(json.dumps(check_weight(a)), flush=True)
