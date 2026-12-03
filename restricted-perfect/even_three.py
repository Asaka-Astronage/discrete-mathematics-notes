"""Complete even three-prime search for fixed ell, without a size or exponent cap."""
import argparse
from collections import Counter
from chains import certify_prime, exact_root, local, verified_factors
from exponents import prime_table


def floor_root(n, k):
    if n < 2:
        return n
    lo, hi = 0, 1 << ((n.bit_length() + k - 1)//k)
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


class Three:
    def __init__(self, ell):
        self.ell = ell
        self.C = 2**ell - 1
        self.primes = prime_table(10000)[1:]
        self.counts = Counter()
        self.hits = set()

    def exponent(self, q, N, H, amin):
        # Solve A(q^c)=N/H, using the local geometric sum.
        den = q*H - (q-1)*N
        if den <= 0:
            return None
        power, rem = divmod((q**self.ell - q + 1)*H, den)
        if rem or power < q**amin:
            return None
        c = 0
        while power % q == 0:
            power //= q
            c += 1
        return c if power == 1 else None

    def test(self, p, b, q, cmin):
        if p == q or q < 3 or q % 2 == 0:
            return
        N, H = self.D*p**b, self.R*local(p, b, self.ell)
        c = self.exponent(q, N, H, cmin)
        if c is not None and certify_prime(p) and certify_prime(q):
            n = (1 << self.a) * p**b * q**c
            if self.R * local(p, b, self.ell) * local(q, c, self.ell) != 2*n:
                raise ArithmeticError("failed exact hit check")
            self.hits.add(n)
            print(f"HIT ell={self.ell} n={n} factors={(self.a,p,b,q,c)}", flush=True)

    def known(self, p, b):
        self.counts["one_power"] += 1
        H = self.R * local(p, b, self.ell)
        delta = self.D * p**b - H
        if delta <= 0:
            return
        power, rem = divmod(H, delta)
        if not rem:
            q = exact_root(power, self.ell)
            if q is not None:
                self.test(p, b, q, self.ell)
        self.test(p, b, power+1, self.ell+1)

    def pair(self, p, q, bmin, cmin):
        if min(p,q) < 3 or p == q or p%2==0 or q%2==0:
            return
        self.counts["fixed_pair"] += 1
        if self.R*p*q <= self.D*(p-1)*(q-1):
            return
        # Find a corner above target. Below it the union of two finite strips
        # contains every solution, and the unbounded coordinate is solved exactly.
        b, c = bmin, cmin
        while self.R*local(p,b,self.ell)*local(q,c,self.ell) <= self.D*p**b*q**c:
            b += 1
            c += 1
        for i in range(bmin, b):
            self.test(p, i, q, cmin)
        for j in range(cmin, c):
            self.test(q, j, p, bmin)

    def optional(self, p, v):
        # R=p^v and the exponent at p is >ell.
        ell = self.ell
        if self.R // p >= self.C:
            return
        b = max(ell+1, v)
        H = self.R*local(p,b,ell)
        gap = self.D*p**b-H
        if gap <= 0:
            return
        limit_gap = self.D*(p-1) - self.R*p
        if limit_gap <= 0:
            if limit_gap == 0:
                raise ArithmeticError("R=C*(p-1) contradicts parity")
            while self.D*p**b > self.R*local(p,b,ell):
                self.known(p,b)
                b += 1
            return
        # z=A_p/(D/R-A_p) increases from H/gap towards R*p/limit_gap.
        lower, upper = H//gap, (self.R*p)//limit_gap
        self.counts["largest_interval"] = max(self.counts["largest_interval"], upper-lower)
        for q in range(max(3, (lower+1)|1), upper+2, 2):
            self.pair(p, q, b, ell+1)
        # For c=ell, q^ell rather than q is in that interval.
        qmin = floor_root(lower, ell)
        for q in range(max(3, qmin|1), floor_root(upper, ell)+1, 2):
            self.pair(p, q, b, ell)

    def run(self, reduced=False):
        ell, C = self.ell, self.C
        self.a = ell
        last_a = min(2*ell-2, ell+8) if reduced else 2*ell-2
        while self.a <= last_a:
            self.D = 2**(self.a+1)
            self.R = self.D-C
            R = self.R
            self.counts["two_exponents"] += 1
            # R-1 has exact 2-part 2^ell > sqrt(R). If a base raised to
            # (R-1)/2 is -1 mod R, every prime divisor is 1 mod 2^ell.
            if any(pow(x, (R-1)//2, R) == R-1 for x in (2, 3, 5, 7, 11, 13, 17)):
                self.counts["prime_R"] += 1
                self.a += 1
                continue
            q = next((p for p in self.primes if R % p == 0), None)
            if q is None:
                factors = verified_factors(R)
                if len(set(factors)) > 2 or len(factors) == 1:
                    self.a += 1
                    continue
                q = factors[0]
            rest, j = R, 0
            while rest % q == 0:
                rest //= q
                j += 1
            if rest == 1:
                if j > 1:
                    if j <= ell:
                        self.known(q,ell)
                    self.optional(q,j)
            else:
                # A second base must account for the entire remainder. Extra
                # composite roots cannot cause a certified hit.
                for v in range(1, rest.bit_length()):
                    p = exact_root(rest,v)
                    if p is not None:
                        self.pair(p, q, max(v,ell), max(j,ell))
            self.a += 1
        print(f"ell={ell} last_a={self.a-1} {dict(self.counts)} hits={sorted(self.hits)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ell_max", type=int)
    parser.add_argument("--ell-min", type=int, default=2)
    parser.add_argument("--reduced", action="store_true", help="also apply the uniform offset bound in PARTIAL.md §5")
    args = parser.parse_args()
    for ell in range(args.ell_min, args.ell_max+1):
        Three(ell).run(args.reduced)
