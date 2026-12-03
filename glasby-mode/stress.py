"""Target high p-adic divisibility and large row/large power transitions."""
from collections import Counter
from math import comb, gcd
from random import Random
import json

from certify import primes_to, tie_residue

STRESS_PRIMES = primes_to(5003)

SEED = 260414639


def diff_prefix(s, power, p, depth, modulus):
    """(D_s - D_{s-1}) / p^power modulo a power <= p^(depth*power)."""
    t = pow(p, power, modulus)
    value = 0
    for i in range(depth, 0, -1):
        diff = pow(comb(s, i), power, modulus) - pow(comb(s - 1, i), power, modulus)
        value = (value * t + diff) % modulus
    return value


def lift_root(p, exponent, depth, root):
    derivative = exponent * (pow(root, exponent - 1, p) - pow(root - 1, exponent - 1, p))
    if gcd(derivative, p) != 1 or depth >= p:
        raise ValueError("Hensel derivative or factorial is not a unit")
    inverse = pow(derivative, -1, p)
    modulus = p
    for _ in range(1, depth * exponent):
        next_mod = modulus * p
        residue = diff_prefix(root, exponent, p, depth, next_mod)
        if residue % modulus:
            raise ArithmeticError("root did not lift")
        digit = -(residue // modulus) * inverse % p
        root += digit * modulus
        modulus = next_mod
    if diff_prefix(root, exponent, p, depth, modulus):
        raise ArithmeticError("incorrect root at target precision")
    return root, modulus


def rows_for(s, a):
    lo = 2 * s - 3 + (s - 1 + a - 1) // a
    hi = 2 * s - 2 + (s + a - 1) // a
    for m in range(lo, hi + 1):
        if a * (m + 1) // (2 * a + 1) + 1 != s:
            raise ArithmeticError("index mismatch")
        yield m


def padic_stress(rng):
    counts = Counter()
    largest = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 43, 61):
        depth = min(p - 1, 4)
        for exponent in range(3, 33):
            if exponent % p == 0:
                continue
            roots = [r for r in range(2, p) if pow(r, exponent, p) == pow(r - 1, exponent, p)]
            for root in roots:
                base, modulus = lift_root(p, exponent, depth, root)
                for multiplier in (1, rng.randrange(2, 10000)):
                    s = base + multiplier * modulus
                    if diff_prefix(s, exponent, p, depth, modulus):
                        raise ArithmeticError("adversarial input missed requested precision")
                    depth2 = depth + 1
                    while depth2 <= depth + 8:
                        if diff_prefix(s, exponent, p, depth2, p ** (depth2 * exponent)):
                            break
                        depth2 += 1
                    if depth2 > depth + 8 or depth2 >= s:
                        raise ArithmeticError(f"unresolved high-valuation input {(s, p, exponent)}")
                    counts["constructed_indices"] += 1
                    counts["excluded_parameter_triples"] += len(list(rows_for(s, p)))
                    counts["max_terms_needed"] = max(counts["max_terms_needed"], depth2)
                    largest = max(largest, s)
    return dict(counts=counts, max_s=str(largest))


def unit_stress(rng):
    # m=3s-1-delta exhausts the rows associated to index s for weight one.
    centers = {2**j for j in range(20, 51, 2)}
    centers.update(10**j for j in range(6, 16))
    centers.update(3**j for j in range(15, 32, 2))
    centers.update(rng.randrange(10**6, 10**15) for _ in range(40))
    indices = sorted({c + offset for c in centers for offset in (-1, 0, 1)})
    counts = Counter()
    max_l = 0
    for s in indices:
        powers = {3, 4, 5, 16, s // 2, 2 * s, 10 * s, s * s}
        powers.update(s + j for j in (-2, -1, 0, 1, 2))
        powers.update(rng.randint(3, 3 * s) for _ in range(5))
        for delta in (1, 2, 3):
            m = 3 * s - 1 - delta
            for e in powers:
                for p in STRESS_PRIMES:
                    if tie_residue(m, s, 1, e, p):
                        break
                else:
                    raise ArithmeticError(f"modular filters inconclusive at {(m, s, e)}")
                counts["excluded_parameter_triples"] += 1
            max_l = max(max_l, max(powers))
    return dict(counts=counts, distinct_s=len(indices), max_m=3 * indices[-1] - 2,
                max_l=str(max_l))


if __name__ == "__main__":
    rng = Random(SEED)
    print(json.dumps(dict(seed=SEED, odd_weights=padic_stress(rng), unit=unit_stress(rng))))
