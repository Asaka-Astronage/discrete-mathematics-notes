"""All weights a >= 2 and all exponents, via the prime sieve in odd_sieve.c."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess
import tempfile
from certify import cross_check, possible_powers, primes_to, verify_exponent
from stress import rows_for


def sieve(executable, limit):
    with tempfile.TemporaryFile(mode="w+t", dir=Path(executable).parent) as listing:
        subprocess.run([executable, str(limit)], stdout=listing, check=True)
        listing.seek(0)
        for line in listing:
            p, s = map(int, line.split())
            if not 2 < p < s <= limit:
                raise ArithmeticError(f"bad sieve output {(p, s)}")
            yield p, s


def eligible_weights(factors, limit):
    weights = [1]
    for p, multiplicity in factors:
        expanded = []
        for a in weights:
            for _ in range(multiplicity + 1):
                if a >= limit:
                    break
                expanded.append(a)
                a *= p
        weights = expanded
    return (a for a in weights if a > 1)


def run(executable, upper_m):
    bound = (upper_m + 2) // 2
    candidates = defaultdict(list)
    counts = Counter()
    for p, s in sieve(executable, bound):
        counts["prime_square_hits"] += 1
        for exponent in possible_powers(s, p):
            base = p**exponent
            modulus = base * base
            multiplicity = 1
            while pow(s, exponent, modulus) == pow(s - 1, exponent, modulus):
                multiplicity += 1
                modulus *= base
            candidates[s, exponent].append((p, multiplicity))
    for (s, exponent), factors in candidates.items():
        # An admissible a divides the product of the eligible prime powers.
        if len(factors) != len({p for p, _ in factors}):
            raise ArithmeticError("duplicate prime")
        for a in eligible_weights(factors, s):
            for m in rows_for(s, a):
                if 2 <= m <= upper_m:
                    verify_exponent(m, s, a, exponent, counts)
                    counts["tested_after_divisibility"] += 1
    return dict(m=[2, upper_m], positive_a="all >= 2", positive_l="all",
                max_s=bound, counts=counts)


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--binary", default=".build/odd_sieve")
    args.add_argument("--m-max", type=int, default=1000000)
    options = args.parse_args()
    binary = str(Path(options.binary).resolve())
    cross_check()
    # Independent exhaustive comparison including multiplicities of output.
    bound = 350
    expected = [(p, s) for p in primes_to(bound) if p > 2 for s in range(p+1, bound+1)
                if s % p not in (0, 1) and pow(s, p-1, p*p) == pow(s-1, p-1, p*p)]
    if sorted(sieve(binary, bound)) != expected:
        raise ArithmeticError("prime-square sieve disagrees with elementary enumeration")
    print(json.dumps(run(binary, options.m_max)))
