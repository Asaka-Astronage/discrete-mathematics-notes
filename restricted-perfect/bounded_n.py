"""An independent full-core search using the reduced missing abundancy ratio."""
import argparse
import sys
from collections import Counter
from math import gcd, prod
from chains import certify_prime, exact_root, local, verified_factors
from exponents import next_limit, prime_table
from thin_bound import WeightBound


class Bounded:
    def __init__(self, B, ell, trace, thin=1, small_support=False, factor_bits=85):
        self.B, self.ell, self.trace = B // thin, ell, trace
        self.thin = thin
        self.target = 2*thin
        self.small_support = small_support
        self.factor_bits = factor_bits
        self.weights = WeightBound(self.B, thin) if thin > 1 else None
        self.small = prime_table(1000)
        self.counts = Counter()
        self.hits = set()

    def last(self, m, R, D, first):
        self.counts["last"] += 1
        for a in range(self.ell, R.bit_length()):
            q = exact_root(R, a)
            if q is not None and q >= first and local(q, a, self.ell) == D and certify_prime(q):
                self.hit(m * R)

    def hit(self, n):
        self.hits.add(n*self.thin)
        print(f"HIT ell={self.ell} n={n*self.thin}", flush=True)

    def append(self, m, s, q, e, first, used, locals_, max_count, score):
        ell, B = self.ell, self.B
        a = max(ell, e)
        pp = q**a
        v = local(q, a, ell)
        while m * pp <= B and pp * v <= self.target * B:
            self.counts["powers"] += 1
            n, total = m * pp, s * v
            if total >= self.target*n:
                if total == self.target*n:
                    self.hit(n)
                break
            next_score = score + self.weights.score(q, pp, v) if self.weights else 0
            if not self.weights or self.weights.possible(next_score, first, used + (q,)):
                self.visit(n, total, first, used + (q,), locals_ + (v,), max_count-1, next_score)
            pp *= q
            v += pp

    def visit(self, m, s, first, used, locals_, h, score):
        B, ell = self.B, self.ell
        g = gcd(self.target*m, s)
        R, D = s // g, self.target*m // g
        if h == 0 or m * R > B or gcd(R, m*self.thin) != 1:
            return
        gap = self.target*m - s
        # Each additional power is >= p^ell >= s/(K*m-s), and >= first^ell.
        base = max((s + gap - 1)//gap, first**ell)
        capacity = B // m
        while h > 1 and base**h > capacity:
            h -= 1
        if h > 1 and self.small[-1]**ell >= base:
            product, k = 1, 0
            top, bottom = s, self.target*m
            for p in self.small:
                if p < first or p in used or self.thin % p == 0 or p**ell < base:
                    continue
                product *= p**ell
                if product > capacity:
                    h = k
                    break
                top *= p
                bottom *= p-1
                k += 1
                if k == h:
                    break
            if k == h and top <= bottom:
                return
        if h == 0:
            return
        if self.small_support and self.thin == 1:
            width = len(used) + h
            if width <= 3 or (width <= 5 and used[0] != 2):
                return
            if ell == 2 and used == (2,) and m * R**4 > B:
                # A composite R forces two squares and two further powers > R
                # (PARTIAL.md §4). Fermat witnesses only reject composites.
                if any(gcd(x, R) == 1 and pow(x, R-1, R) != 1 for x in (2,3,5,7)):
                    return
        if h == 1:
            self.last(m, R, D, first)
            return
        if R == 1:
            # The still missing factors must supply the integer ratio D>=2.
            limit = next_limit(self.thin*m, s, h)
            for q in prime_table(1 << limit.bit_length()):
                if q > limit:
                    break
                if q >= first and q not in used and self.thin % q:
                    self.append(m, s, q, 1, q+1, used, locals_, h, score)
            return
        small = {}
        rem = R
        for q in self.small:
            if rem % q == 0:
                if q < first:
                    return
                e = 0
                while rem % q == 0:
                    e += 1
                    rem //= q
                small[q] = e
            if rem == 1:
                break
        required = {q: max(ell, e) for q, e in small.items()}
        reserved = prod(q**a for q, a in required.items())
        if len(small) + (rem > 1) > h or rem * reserved > capacity:
            return
        minimum_sum = prod(local(q, a, ell) for q, a in required.items())
        if s * minimum_sum > self.target*m*reserved:
            return
        if small:
            q = max(small, key=lambda p: p**required[p])
            self.append(m, s, q, small[q], first, used, locals_, h, score)
            return
        # Every prime in R occurs in one of the assigned local sums.
        piece = min(d for v in locals_ if (d := gcd(v, R)) > 1)
        limit = next_limit(self.thin*m, s, h)
        if limit < first:
            return
        if piece.bit_length() > self.factor_bits and (limit <= 5000 or 5001**(2*ell) > capacity):
            # With at least two missing bases the smaller also satisfies
            # q^(2*ell) <= capacity. The one-base possibility is checked first.
            self.last(m, R, D, first)
            limit = min(limit, 5000)
            self.counts["free"] += 1
            for q in prime_table(1 << limit.bit_length()):
                if q > limit or q**(2*ell) > capacity:
                    break
                if q >= first and q not in used and self.thin % q:
                    self.append(m, s, q, 1, q+1, used, locals_, h, score)
            return
        if self.trace and piece.bit_length() > 98:
            print(f"factor ell={ell} digits={len(str(piece))} piece={piece} size={m} h={h}", file=sys.stderr, flush=True)
        factors = Counter(verified_factors(piece))
        if len(factors) > h or min(factors) < first:
            return
        if m * R * prod(q**max(0, ell-e) for q, e in factors.items() if R % (q**(e+1)) != 0) > B:
            return
        q = max(factors, key=lambda p: p**max(ell, factors[p]))
        self.append(m, s, q, factors[q], first, used, locals_, h, score)

    def run(self):
        product, width = 1, 0
        for p in self.small:
            product *= p**self.ell
            if product > self.B:
                break
            width += 1
        if width < 2:
            return False
        if width >= len(self.small):
            raise ValueError("insufficient prime table")
        limit = next_limit(self.thin, 1, width)
        for q in self.small:
            if q > limit:
                break
            if self.thin % q:
                self.append(1, 1, q, 1, q, (), (), width, 0)
        if limit >= self.small[-1]:
            raise ValueError("insufficient seed table")
        print(f"ell={self.ell} thin={self.thin} width={width} {dict(self.counts)} hits={sorted(self.hits)}", flush=True)
        return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("decimal_power", type=int)
    parser.add_argument("--ell-min", type=int, default=2)
    parser.add_argument("--ell-max", type=int, default=1000)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--thin", type=int, default=1, help="specified product of prime powers of exponent below ell")
    parser.add_argument("--small-support", action="store_true", help="use the separately proved small-support exclusions")
    parser.add_argument("--factor-bits", type=int, default=85)
    args = parser.parse_args()
    if args.thin < 1:
        parser.error("--thin must be positive")
    multiplicities = Counter(verified_factors(args.thin))
    for ell in range(args.ell_min, args.ell_max + 1):
        if max(multiplicities.values(), default=0) >= ell:
            continue
        if not Bounded(10**args.decimal_power, ell, args.trace, args.thin,
                       args.small_support, args.factor_bits).run():
            break
