"""A uniform lower bound for solutions containing an exponent below ell."""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import count
from math import isqrt, prod


@lru_cache(maxsize=8)
def maxima(d, ell=2):
    best = {}
    for p in count(2):
        # Monotonicity in p extends this inequality to all larger primes.
        if p**d <= (p-1)**d * p**ell:
            return best
        if any(p % q == 0 for q in range(2, isqrt(p) + 1)):
            continue
        a, pp = ell, p**ell
        s = 1 + pp
        current = Fraction(s**d, pp**(d+1))
        while True:
            pp *= p
            s += pp
            following = Fraction(s**d, pp**(d+1))
            if following <= current:
                break
            current = following
            a += 1
        if current > 1:
            best[p] = (a, current)


def bound(d, ell=2, thin=None):
    best = maxima(d, ell)
    if thin is not None:
        available = prod(v for p, (_, v) in best.items() if thin % p)
        lower = Fraction((2*thin)**d * thin) / available
    else:
        M = prod(v for _, v in best.values())
        # For a thin prime r >= 5 use r >= 5 and M_r >= 1.
        lower = min(Fraction(2**d * r**(d+1)) * best.get(r, (0, 1))[1] / M for r in [2, 3])
        lower = min(lower, Fraction(2**d * 5**(d+1)) / M)
    lower_int = -(-lower.numerator // lower.denominator)
    return lower_int, {p: a for p, (a, _) in best.items()}


def ceil_log_ratio(num, den):
    k = num.bit_length() - den.bit_length()
    within = num <= (den << k) if k >= 0 else (num << -k) <= den
    return k if within else k+1


class WeightBound:
    """Dyadic upper bounds for A(C)^d / C, used to prune large thin cofactors."""
    def __init__(self, bound, thin, d=1200):
        self.d = d
        self.weights = {p: ceil_log_ratio(v.numerator, v.denominator)
                        for p, (_, v) in maxima(d).items() if thin % p}
        self.required = ceil_log_ratio((2*thin)**d, bound)
        self.prime_caps = {}

    @lru_cache(maxsize=20000)
    def score(self, p, pp, local_sum):
        if p > 2*self.d:
            # (p/(p-1))^d < sum (d/(p-1))^j <= 2.
            return 1 - (pp.bit_length()-1)
        if p not in self.prime_caps:
            self.prime_caps[p] = ceil_log_ratio(p**self.d, (p-1)**self.d)
        cap = self.prime_caps[p] - (pp.bit_length()-1)
        # For very large powers the limiting bound is already sharp enough.
        if pp.bit_length() > 60:
            return cap
        return min(cap, ceil_log_ratio(local_sum**self.d, pp**(self.d+1)))

    def possible(self, score, first, used):
        unused = sum(w for p, w in self.weights.items() if p >= first and p not in used)
        return score + unused >= self.required


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="+")
    parser.add_argument("--ell", type=int, default=2,
                        help="lower bound on the threshold for the local sums")
    parser.add_argument("--thin", type=int, help="fix the product of prime powers below the threshold")
    args = parser.parse_args()
    if args.ell < 2 or min(args.d) < 1 or (args.thin is not None and args.thin < 1):
        parser.error("ell must be at least 2, d and thin must be positive")
    for d in args.d:
        cutoff, active = bound(d, args.ell, args.thin)
        print(f"d={d} n_at_least={cutoff} maximizing_exponents={active}", flush=True)
