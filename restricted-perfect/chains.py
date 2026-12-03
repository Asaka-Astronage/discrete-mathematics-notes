"""Exact factor-chain search on full integers. A size, a support bound, or both."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
import subprocess


def primes_upto(bound):
    primes = []
    for n in range(2, bound + 1):
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
    return primes


@lru_cache(maxsize=100000)
def verified_factors(n):
    """GNU factor proposes factors. Check their product and certify each via Lucas."""
    if n == 1:
        return ()
    if n < 2:
        raise ValueError(n)
    if n <= 50000:
        out = []
        d = 2
        while d * d <= n:
            while n % d == 0:
                out.append(d)
                n //= d
            d = 3 if d == 2 else d + 2
        if n > 1:
            out.append(n)
        return tuple(out)
    try:
        line = subprocess.check_output(["factor", str(n)], text=True,
                                       timeout=1.5 if n.bit_length() > 100 else None)
    except subprocess.TimeoutExpired:
        # Computational shortcuts only propose factors. Prime certificates and
        # the multiplication check below decide their validity.
        if all(pow(a, n-1, n) == 1 for a in (2, 3, 5)) and certify_prime(n):
            return (n,)
        from ecm import propose
        for b1, b2, curves in [(2000, 100000, 24), (10000, 500000, 60),
                               (30000, 1500000, 150)]:
            divisor = propose(n, b1, b2, curves)
            if divisor is not None:
                if not (1 < divisor < n and n % divisor == 0):
                    raise ArithmeticError("invalid proposed divisor")
                return tuple(sorted(verified_factors(divisor) + verified_factors(n//divisor)))
        line = subprocess.check_output(["factor", str(n)], text=True)
    out = tuple(map(int, line.split(":")[1].split()))
    if not out or prod(out) != n or not all(certify_prime(p) for p in set(out)):
        raise ArithmeticError(f"invalid factorization for {n}")
    return out


@lru_cache(maxsize=100000)
def certify_prime(p):
    if p <= 50000:
        return verified_factors(p) == (p,) if p >= 2 else False
    qs = set(verified_factors(p - 1))
    # The order of a witness modulo p is divisible by the full q-part of p-1.
    # Their lcm is p-1 and divides phi(p), forcing phi(p) >= p-1.
    for q in qs:
        for a in range(2, p):
            if pow(a, p - 1, p) != 1:
                return False
            if gcd(pow(a, (p - 1) // q, p) - 1, p) == 1:
                break
        else:
            return False
    return True


def local(p, exp, ell):
    return 1 + (p**(exp + 1) - p**ell) // (p - 1)


def exact_root(n, e):
    if e == 1:
        return n
    if e == 2:
        root = isqrt(n)
    else:
        hi = 1 << ((n.bit_length() + e - 1) // e)
        lo = hi >> 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if mid**e <= n:
                lo = mid
            else:
                hi = mid
        root = lo
    return root if root**e == n else None


class Search:
    def __init__(self, ell, bound, width, exponent):
        self.ell, self.bound, self.width, self.exponent = ell, bound, width, exponent
        self.nodes = self.expanded = 0
        self.hits = []
        self.small_primes = primes_upto(100)

    def visit(self, m, sigma, assigned, pending, prime, first):
        ell, bound = self.ell, self.bound
        min_exp = max(ell, pending.get(prime, 0))
        if prime < first or len(assigned) >= self.width:
            return
        before = pending.copy()
        before.pop(prime, None)
        reserved = prod(q**max(ell, e) for q, e in before.items())
        pp = prime ** min_exp
        s = local(prime, min_exp, ell)
        exp = min_exp
        while exp <= self.exponent and (bound is None or m * pp * reserved <= bound):
            self.nodes += 1
            n = m * pp
            total = sigma * s
            if total == 2 * n:
                self.hits.append((n, assigned + (prime,)))
                print(f"HIT ell={ell} n={n}", flush=True)
            if total >= 2 * n or len(assigned) + 1 == self.width:
                # A(p^a) increases strictly with a >= ell.
                if total >= 2 * n:
                    break
            else:
                remaining = total // gcd(total, 2 * n)
                if gcd(remaining, n) == 1 and (bound is None or n * remaining <= bound):
                    self.expand(n, total, assigned + (prime,), before, remaining, s, first)
            exp += 1
            pp *= prime
            s += pp

    def expand(self, n, total, assigned, before, remaining, latest, first):
        ell, bound = self.ell, self.bound
        if remaining == 1:
            raise ArithmeticError("a proper divisor of 2*n cannot exceed n")
        # For old pending primes use exact valuations in the current residual.
        # Every other prime of the residual must divide the latest local sum.
        pending = {}
        rest = remaining
        for q in before:
            if rest % q:
                raise ArithmeticError("lost mandatory prime")
            e = 0
            while rest % q == 0:
                rest //= q
                e += 1
            pending[q] = e
        if len(assigned) + len(pending) + (rest > 1) > self.width:
            return
        if bound is not None and n * rest * prod(q**max(ell, e) for q, e in pending.items()) > bound:
            return
        if latest % rest:
            raise ArithmeticError("residual accounting error")
        if rest.bit_length() > 68 and self.width - len(assigned) <= 6:
            for q in self.small_primes:
                while rest % q == 0:
                    rest //= q
                    pending[q] = pending.get(q, 0) + 1
            slots = self.width - len(assigned) - len(pending)
            if slots < (rest > 1):
                return
            if slots == 1 and rest > 1:
                # Any completion has rest=q^e with e<=exponent. Composite
                # roots only add branches and are checked if an equality occurs.
                if any(q < first or e > self.exponent for q, e in pending.items()):
                    return
                for e in range(1, min(self.exponent, rest.bit_length() - 1) + 1):
                    root = exact_root(rest, e)
                    if root is not None and root >= first:
                        self.fixed(n, total, assigned, {**pending, root: e})
                return
        pending.update(Counter(verified_factors(rest)))
        if len(assigned) + len(pending) > self.width or min(pending) < first:
            return
        if max(pending.values()) > self.exponent:
            return
        if bound is not None and n * prod(q**max(ell, e) for q, e in pending.items()) > bound:
            return
        # Fixed support: sieve each local value by the allowed primes before
        # starting a new costly factorization. Remaining multiplicities are exact.
        if len(assigned) + len(pending) == self.width:
            self.fixed(n, total, assigned, pending)
            return
        self.expanded += 1
        q = max(pending, key=lambda p: p**max(ell, pending[p]))
        self.visit(n, total, assigned, pending, q, first)

    def fixed(self, n, total, assigned, pending):
        available = sorted({2, *assigned, *pending})
        # Candidate exponents on each mandatory prime must have local factors
        # supported by these primes. Enumerate all surviving combinations.
        options = []
        for p, e in pending.items():
            exps = []
            a = max(e, self.ell)
            pp = p**a
            s = local(p, a, self.ell)
            while a <= self.exponent and (self.bound is None or n * pp <= self.bound):
                rem = s
                for q in available:
                    while rem % q == 0:
                        rem //= q
                if rem == 1:
                    exps.append((pp, s))
                a += 1
                pp *= p
                s += pp
            if not exps:
                return
            options.append(exps)

        def finish(i, m, v):
            if self.bound is not None and m > self.bound:
                return
            if i == len(options):
                if v == 2 * m:
                    if all(certify_prime(p) for p in pending):
                        self.hits.append((m, assigned + tuple(pending)))
                        print(f"HIT ell={self.ell} n={m}", flush=True)
                return
            for pp, s in options[i]:
                finish(i + 1, m * pp, v * s)
        finish(0, n, total)

    def run(self):
        for p in self.small_primes:
            if p**self.width <= 2 * (p - 1)**self.width:
                return
            self.visit(1, 1, (), {}, p, p)
        raise RuntimeError("extend seed prime list")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--exponent", type=int)
    parser.add_argument("--ell-min", type=int, default=2)
    parser.add_argument("--ell-max", type=int)
    args = parser.parse_args()
    if args.bound is None and (args.width is None or args.exponent is None):
        parser.error("unbounded n requires --width and --exponent")
    if min(x for x in (args.bound, args.width, args.exponent, args.ell_min) if x is not None) < 1:
        parser.error("positive bounds required")
    primes = primes_upto(200)
    emax = args.exponent or args.bound.bit_length()
    for ell in range(args.ell_min, min(args.ell_max or emax, emax) + 1):
        width = args.width or len(primes)
        if args.bound is not None:
            primorial = 1
            for i, p in enumerate(primes):
                primorial *= p
                if primorial**ell > args.bound:
                    width = min(width, i)
                    break
            else:
                raise RuntimeError("extend primorial table")
        if width < 2:
            break
        search = Search(ell, args.bound, width, emax)
        search.run()
        print(f"ell={ell} width={width} nodes={search.nodes} expanded={search.expanded} hits={len(search.hits)}", flush=True)


if __name__ == "__main__":
    main()
