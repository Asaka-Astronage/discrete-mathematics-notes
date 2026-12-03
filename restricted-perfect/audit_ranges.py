"""Check that every necessary pair (ell,t) has a complete zero-hit log row."""
import argparse
import ast
import re
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path


def prime_list(n):
    return [p for p in range(2,n+1) if all(p % d for d in range(2,isqrt(p)+1))]


def max_exponent(n):
    high = 0
    for p in prime_list(n):
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        high = max(high,a)
    return high


def audit(power, only_thin=None):
    B = 10**power
    primes = prime_list(1000)
    width = 0
    primorial = 1
    for p in primes:
        if (primorial*p)**2 > B:
            break
        primorial *= p
        width += 1
    upper = prod(Fraction(p,p-1) for p in primes[:width])
    # Strictly 2*t < upper; rounding up includes a harmless endpoint if exact.
    max_t = upper.numerator // (2*upper.denominator)
    print(f"B=10^{power} max_width={width} prime={primes[width-1]} upper={upper} max_t={max_t}")
    if only_thin is not None and not 1 <= only_thin <= max_t:
        raise ValueError(f"thin must lie in [1,{max_t}]")
    for t in range(1,max_t+1) if only_thin is None else [only_thin]:
        path = Path(f"bounded{power}_t{t}.log")
        rows = {}
        for line in path.read_text().splitlines():
            match = re.fullmatch(r"ell=(\d+) thin=(\d+) width=(\d+) (\{.*\}) hits=\[\]",line)
            if match is None or int(match[2]) != t:
                raise ValueError(f"invalid, incomplete, or nonzero row in {path}: {line}")
            ell = int(match[1])
            if ell in rows:
                raise ValueError(f"duplicate ell={ell} in {path}")
            rows[ell] = ast.literal_eval(match[4]).get("powers",0)
        # The solver uses 6^ell as the lower size of a core with two bases.
        # Smaller cores have A(c)<2. Every possible ell is tested below.
        expected = {ell for ell in range(2,B.bit_length()+1)
                    if ell > max_exponent(t) and t*6**ell <= B}
        if set(rows) != expected:
            raise ValueError(f"missing/extra ell for t={t}: {set(rows)^expected}")
        print(f"t={t} ell={min(rows)}..{max(rows)} powers={sum(rows.values())} hits=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("decimal_power",type=int)
    parser.add_argument("--thin", type=int, help="audit all threshold rows for this single thin cofactor")
    args = parser.parse_args()
    audit(args.decimal_power, args.thin)
