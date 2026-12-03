"""Complete direct divisor-sum sieve on a short interval, for every ell >= 2."""
import argparse
from array import array
from math import isqrt


def run(limit, crosscheck=False):
    spf = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p
    eligible = []
    for d in range(2, limit + 1):
        m, height = d, limit.bit_length()
        while m > 1 and height >= 2:
            p = spf[m]
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            height = min(height, e)
        if height >= 2:
            eligible.append((d, height))
    for ell in range(2, limit.bit_length()):
        sums = array("Q", [1]) * (limit + 1)
        for d, height in eligible:
            if height >= ell:
                for n in range(d, limit + 1, d):
                    sums[n] += d
        if crosscheck and ell <= 4:
            products = array("Q", [0]) * (limit + 1)
            products[1] = 1
            for n in range(2, limit+1):
                p = spf[n]
                rest, pp, a = n, 1, 0
                while rest % p == 0:
                    rest //= p
                    pp *= p
                    a += 1
                factor = 1 if a < ell else 1 + (p*pp - p**ell)//(p-1)
                products[n] = products[rest] * factor
            if products[1:] != sums[1:]:
                raise ArithmeticError("divisor sieve and prime-power products differ")
            print(f"ell={ell} direct/product checked at all {limit} integers", flush=True)
        hits = [n for n in range(1, limit + 1) if sums[n] == 2*n]
        abundant = sum(sums[n] > 2*n for n in range(1, limit + 1))
        print(f"ell={ell} limit={limit} abundant={abundant} hits={hits}", flush=True)
    print("For larger ell only d=1 contributes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--crosscheck", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.limit <= 10_000_000:
        parser.error("use 1 <= limit <= 10000000")
    run(args.limit, args.crosscheck)
