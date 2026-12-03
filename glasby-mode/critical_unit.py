"""Check the remaining odd powers and odd central comparison in UNIT_WEIGHT.md."""
import argparse
from collections import Counter
from math import gcd, isqrt
import json
from certify import PRIMES, cross_check, tie_residue, verify_exponent


def first_in_interval(r, modulus, lower):
    return lower + (r - lower) % modulus


def check(s, counts):
    m = 3*s - 2
    lower, upper = isqrt(s) + 1, 3*s
    modulus, survivors = 2, [1]
    for p in PRIMES:
        if len(survivors) * ((upper-lower)//modulus + 1) <= 30:
            break
        period = p-1
        common = gcd(period, modulus)
        # Exponents under consideration are odd.
        allowed = [False] * period
        for e in range(1, period, 2):
            allowed[e] = tie_residue(m, s, 1, e, p) == 0
        if p == 2 or all(allowed[e] for e in range(1, period, 2)):
            continue
        new_mod = modulus * (period//common)
        lifted = []
        for r in survivors:
            for j in range(period//common):
                u = r + j * modulus
                if allowed[u % period] and first_in_interval(u, new_mod, lower) < upper:
                    lifted.append(u)
        if not lifted:
            return
        if len(lifted) <= 500:
            modulus, survivors = new_mod, lifted
    for r in survivors:
        for exponent in range(first_in_interval(r, modulus, lower), upper, modulus):
            verify_exponent(m, s, 1, exponent, counts)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--m-min", required=True, type=int)
    cli.add_argument("--m-max", required=True, type=int)
    a = cli.parse_args()
    if not 30000 <= a.m_min <= a.m_max:
        cli.error("range needs m >= 30000 for the analytic reductions")
    cross_check()
    counts = Counter()
    for m in range(a.m_min + (1-a.m_min) % 6, a.m_max+1, 6):
        check((m+2)//3, counts)
        counts["remaining_rows"] += 1
    print(json.dumps(dict(m=[a.m_min, a.m_max], a=1, positive_l="all", counts=counts)))
