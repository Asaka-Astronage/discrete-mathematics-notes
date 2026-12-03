"""Complete search with bounded support and exponents, without an n/prime cap."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from chains import certify_prime, exact_root, local, primes_upto, verified_factors


@lru_cache(maxsize=16)
def prime_table(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            count = (bound - p*p) // p + 1
            sieve[p*p::p] = bytes(count)
    return tuple(p for p, yes in enumerate(sieve) if yes)


def next_limit(m, s, h):
    # Next smallest missing prime q satisfies s*q^h > 2*m*(q-1)^h.
    low, high = 1, 2
    while s * high**h > 2 * m * (high-1)**h:
        low, high = high, 2 * high
    while low + 1 < high:
        mid = (low + high) // 2
        if s * mid**h > 2*m*(mid-1)**h:
            low = mid
        else:
            high = mid
    return low


class Search:
    def __init__(self, width, emax, ell):
        self.width, self.emax, self.ell = width, emax, ell
        self.counts = Counter()
        self.hits = set()
        self.small = prime_table(2000)

    def hit(self, m, ps):
        # Pure-power tests may introduce composite bases; verify every base.
        if all(certify_prime(p) for p in ps):
            self.hits.add(m)
            print(f"HIT ell={self.ell} n={m} support={ps}", flush=True)

    def append(self, m, s, ps, q, lower, first, local_sums=(), smallest=False):
        if q < first or gcd(m, q) != 1:
            return
        a = max(self.ell, lower)
        pp = q**a
        value = local(q, a, self.ell)
        while a <= self.emax:
            n, total = m * pp, s * value
            self.counts["powers"] += 1
            if total >= 2*n:
                if total == 2*n:
                    self.hit(n, ps + (q,))
                break
            if len(ps) + 1 < self.width:
                self.visit(n, total, ps + (q,), q+1 if smallest else first, local_sums + (value,))
            a += 1
            pp *= q
            value += pp

    def visit(self, m, s, ps, first, local_sums):
        g = gcd(2*m, s)
        R, D = s // g, 2*m // g
        if gcd(R, m) > 1:
            return
        if R == 1:
            raise ArithmeticError("unexpected closed deficient block")
        h = self.width - len(ps)
        if h == 1:
            # R*S(q^a)=D*q^a in lowest terms implies R=q^a and S(q^a)=D.
            self.counts["last"] += 1
            for a in range(self.ell, min(self.emax, R.bit_length()-1) + 1):
                q = exact_root(R, a)
                if q is not None and q >= first and local(q, a, self.ell) == D:
                    self.hit(m * R, ps + (q,))
            return
        if R.bit_length() <= 58:
            factors = Counter(verified_factors(R))
            if len(factors) > h or min(factors) < first or max(factors.values()) > self.emax:
                return
            q = max(factors, key=lambda p: p**max(self.ell, factors[p]))
            self.append(m, s, ps, q, factors[q], first, local_sums)
            return
        # Find a small forced prime before considering free ones.
        for q in self.small:
            if R % q == 0:
                e, rem = 1, R // q
                while rem % q == 0:
                    e += 1
                    rem //= q
                self.append(m, s, ps, q, e, first, local_sums)
                return
        piece = min(d for v in local_sums if (d := gcd(R,v)) > 1)
        if piece.bit_length() <= 105:
            factors = Counter(verified_factors(piece))
            if len(factors) > h or min(factors) < first or max(factors.values()) > self.emax:
                return
            q = max(factors, key=lambda p: p**max(self.ell,factors[p]))
            self.append(m,s,ps,q,factors[q],first,local_sums)
            return
        limit = next_limit(m, s, h)
        self.counts["largest_free_bound"] = max(self.counts["largest_free_bound"], limit)
        if limit < first:
            return
        if limit > 10_000_000:
            factors = Counter(verified_factors(piece))
            if len(factors) <= h and min(factors) >= first and max(factors.values()) <= self.emax:
                q = max(factors, key=lambda p: p**max(self.ell,factors[p]))
                self.append(m,s,ps,q,factors[q],first,local_sums)
            return
        candidates = prime_table(1 << limit.bit_length())
        if h == 2:
            # If R uses both missing bases, the smaller divides R and is <=limit.
            # Otherwise R is a power of one missing base; e=1 is allowed.
            for q in candidates:
                if q > limit:
                    break
                if q >= first and R % q == 0:
                    self.append(m, s, ps, q, 1, first, local_sums)
                    return
            for e in range(1, self.emax + 1):
                q = exact_root(R, e)
                if q is not None:
                    self.append(m, s, ps, q, e, first, local_sums)
            return
        # Guess the smallest missing base, even if not yet forced by R.
        for q in candidates:
            if q > limit:
                break
            if q >= first:
                self.append(m, s, ps, q, 1, first, local_sums, smallest=True)

    def run(self):
        bound = next_limit(1, 1, self.width)
        for p in primes_upto(bound):
            self.append(1, 1, (), p, 1, p)
        print(f"ell={self.ell} width={self.width} emax={self.emax} {dict(self.counts)} hits={sorted(self.hits)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("emax", type=int)
    parser.add_argument("--ell-min", type=int, default=2)
    parser.add_argument("--ell-max", type=int)
    args = parser.parse_args()
    for ell in range(args.ell_min, (args.ell_max or args.emax) + 1):
        Search(args.width, args.emax, ell).run()
