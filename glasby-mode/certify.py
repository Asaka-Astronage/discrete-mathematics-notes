"""Exclude a tie at s=floor(a(m+1)/(2a+1))+1 for all positive a,l.

See PARTIAL.md for the reduction, the tail bounds and the congruences.
Lucas digit products are used only as certificates of a nonzero integer.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import comb, gcd, isqrt
import json


def primes_to(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


PRIMES = primes_to(251)


@lru_cache(maxsize=35000)
def digit_prefix(p, power, weight, n):
    # Residue 0 represents a POSITIVE multiple of p-1: zero terms stay zero.
    exp = power or p - 1
    values = [0]
    weighted = 1
    for i in range(n + 1):
        values.append((values[-1] + pow(weighted, exp, p)) % p)
        if i < n:
            weighted = weighted * (n - i) * weight // (i + 1)
    return values


def digits(n, p):
    out = []
    while n:
        n, rem = divmod(n, p)
        out.append(rem)
    return out


def tie_residue(m, s, a, power, p):
    # Keep the sum over indices < s and the term at s separately.
    n_digits = digits(m, p)
    s_digits = digits(s, p)
    s_digits.extend([0] * (len(n_digits) - len(s_digits)))
    less, equal, den = 0, 1, 1
    key = (p, power % (p - 1), a % p)
    for n, r in zip(reversed(n_digits), reversed(s_digits)):
        pref = digit_prefix(*key, n)
        before = pref[min(r, n + 1)]
        term = pref[r + 1] - before if r <= n else 0
        less = (less * pref[-1] + equal * before) % p
        equal = equal * term % p
        den = den * digit_prefix(*key, r)[-1] % p
    prev_den = 1
    for r in digits(s - 1, p):
        prev_den = prev_den * digit_prefix(*key, r)[-1] % p
    return ((less + equal) * prev_den - less * den) % p


def exact_difference(m, s, a, power):
    def term(n, i):
        return (comb(n, i) * a**i) ** power
    pre = sum(term(m, i) for i in range(s))
    den = sum(term(s, i) for i in range(s + 1))
    prev_den = sum(term(s - 1, i) for i in range(s))
    return (pre + term(m, s)) * prev_den - pre * den


def verify_exponent(m, s, a, exponent, counts):
    for p in PRIMES:
        if tie_residue(m, s, a, exponent, p):
            counts["individual_modular"] += 1
            return
    for p in primes_to(5003):
        if p > PRIMES[-1] and tie_residue(m, s, a, exponent, p):
            counts["individual_large_prime"] += 1
            return
    # Do not construct a multi-gigabit integer in a fallback.
    if exponent * (m + 1) * (1 + a.bit_length()) > 25_000_000:
        raise ArithmeticError(f"uncertified exponent {(m, s, a, exponent)}")
    if exact_difference(m, s, a, exponent) == 0:
        raise ArithmeticError(f"exact tie {(m, s, a, exponent)}")
    counts["individual_exact"] += 1


def cutoff_unit(m, s):
    small, large = sorted((max(s, m + 1 - s) * ((s + 1) // 2), s * s))
    if small == large:
        raise ArithmeticError(f"coincident dominant bases {(m, s)}")
    step = (small + (large - small) - 1) // (large - small)
    return step * (s * (s + 1)).bit_length()


def certify_unit(m, counts):
    s = (m + 1) // 3 + 1
    cutoff = cutoff_unit(m, s)
    counts["max_power_cutoff_for_a1"] = max(counts["max_power_cutoff_for_a1"], cutoff)
    modulus, survivors = 1, [0]
    for p in PRIMES:
        if modulus >= cutoff or len(survivors) * (cutoff // modulus + 1) < 60:
            break
        period = p - 1
        allowed = [e for e in range(period) if tie_residue(m, s, 1, e, p) == 0]
        if len(allowed) == period:
            continue
        common = gcd(modulus, period)
        span = period // common
        new_mod = modulus * span
        inverse = pow(modulus // common, -1, span)
        compatible = {}
        for e in allowed:
            compatible.setdefault(e % common, []).append(e)
        lifted = []
        for r in survivors:
            for e in compatible.get(r % common, ()):
                t = (e - r) // common * inverse % span
                u = r + modulus * t
                if (u or new_mod) < cutoff:
                    lifted.append(u)
        if not lifted:
            return
        # Passing over an unhelpful prime only leaves extra candidates to check.
        if len(lifted) <= 500:
            modulus, survivors = new_mod, lifted
    for r in survivors:
        for exponent in range(r or modulus, cutoff, modulus):
            verify_exponent(m, s, 1, exponent, counts)


def smallest_factors(n):
    factors = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if factors[p] == p:
            for i in range(p * p, n + 1, p):
                if factors[i] == i:
                    factors[i] = p
    return factors


@lru_cache(maxsize=100000)
def possible_powers(s, p):
    if s % p in (0, 1):
        return ()
    w = 1
    modulus = p * p
    while pow(s, p - 1, modulus) == pow(s - 1, p - 1, modulus):
        w += 1
        modulus *= p
    eligible = []
    for e in range(2, 2 * w + 1):
        # A necessary condition independent of the other prime factors of a.
        q = p ** e
        if pow(s, e, q) == pow(s - 1, e, q):
            eligible.append(e)
    return tuple(eligible)


def certify_rows(m_min, m_max, unit_only):
    counts = Counter()
    factors = smallest_factors((m_max + 2) // 2)
    for m in range(m_min, m_max + 1):
        certify_unit(m, counts)
        counts["unit_rows"] += 1
        if unit_only:
            continue
        # Even a and a >= s are already covered for every exponent.
        # s <= ceil((m+1)/2), so start with odd 3 <= a < ceil((m+1)/2).
        for a in range(3, (m + 2) // 2, 2):
            s = a * (m + 1) // (2 * a + 1) + 1
            if a >= s:
                continue
            counts["odd_weight_rows_after_size_bound"] += 1
            for exponent in possible_powers(s, factors[a]):
                q = a**exponent
                if pow(s, exponent, q) == pow(s - 1, exponent, q):
                    verify_exponent(m, s, a, exponent, counts)
    return dict(m=[m_min, m_max], positive_a="1" if unit_only else "all",
                positive_l="all", counts=counts)


def cross_check():
    for m in range(2, 14):
        for s in range(1, m + 1):
            for a in (1, 2, 3, 5):
                for e in (1, 2, 4, 6, 15):
                    actual = exact_difference(m, s, a, e)
                    for p in (2, 3, 5, 7, 11):
                        if tie_residue(m, s, a, e, p) != actual % p:
                            raise ArithmeticError(f"Lucas mismatch at {(m, s, a, e, p)}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--m-min", type=int, default=2)
    cli.add_argument("--m-max", type=int, default=1000)
    cli.add_argument("--unit-only", action="store_true")
    args = cli.parse_args()
    if not 2 <= args.m_min <= args.m_max:
        cli.error("require 2 <= m-min <= m-max")
    cross_check()
    print(json.dumps(certify_rows(args.m_min, args.m_max, args.unit_only)))
