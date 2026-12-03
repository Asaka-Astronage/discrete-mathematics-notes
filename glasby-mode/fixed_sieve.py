"""Exclude all exponents for an odd weight using shared prime-power roots."""
import argparse
from collections import Counter
from math import gcd
import json

from fixed_weights import (M_CHECKED, exclude_roots, initial_roots,
                           inverse_tolerance, power_bound, smallest_prime, valuation)


def common_precision(p, upper):
    """All nontrivial (p-1)-th roots give s outside [1,upper] at this precision."""
    k, modulus = 1, p
    while modulus <= 2*upper:
        k += 1
        modulus *= p
    while True:
        out_of_range = True
        for r in range(2, p):
            root = pow(r, modulus//p, modulus)
            if root % p != r or pow(root, p-1, modulus) != 1:
                raise ArithmeticError("root of unity")
            s = root * pow(root-1, -1, modulus) % modulus
            if s <= upper:
                out_of_range = False
                break
        if out_of_range:
            return k
        k += 1
        modulus *= p


def resonance(a, exponent):
    # delta must equal the leading center and obey its necessary congruence.
    b = a+1
    delta, rem = divmod(b*(exponent-1), 2*exponent)
    return rem == 0 and pow(delta, exponent, a) == pow(delta-1, exponent, a)


def check(a, block_lift=False):
    p = smallest_prime(a)
    b = a+1
    cutoff = power_bound(a, p)
    shared_upper = (100000*b*b*cutoff)**16
    precision = common_precision(p, shared_upper)
    lower = a*(M_CHECKED+2)//(2*a+1)+1
    counts = Counter()
    # For l >= both 2b and 2*precision the common rejection always applies.
    for exponent in range(4, min(cutoff, max(2*b, 2*precision))):
        if gcd(exponent, p-1) == 1:
            continue
        h = valuation(exponent, p)
        d = exponent*valuation(a, p)
        special = exponent < 2*b and resonance(a, exponent)
        if not special and d-h >= precision:
            continue
        if special:
            upper = (1000*b*exponent*inverse_tolerance(a, exponent))**16
            counts["resonant_powers"] += 1
        elif exponent >= 2*b:
            upper = (100000*b*exponent)**16
        else:
            upper = (100000*b*b*exponent)**16
        if p**exponent > exponent * upper**(p-1):
            continue
        roots = initial_roots(p, exponent % (p-1))
        exclude_roots(a, p, exponent, roots, lower, upper, counts, block_lift=block_lift)
        counts["powers_lifted"] += 1
    return dict(a=a, p=p, power_cutoff=cutoff, common_precision=precision, **counts)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--a-min", type=int, default=3)
    cli.add_argument("--a-max", type=int, default=255)
    cli.add_argument("--block-lift", action="store_true")
    args = cli.parse_args()
    if not 3 <= args.a_min <= args.a_max:
        cli.error("require 3 <= a-min <= a-max")
    for a in range(args.a_min | 1, args.a_max+1, 2):
        print(json.dumps(check(a, args.block_lift)), flush=True)
