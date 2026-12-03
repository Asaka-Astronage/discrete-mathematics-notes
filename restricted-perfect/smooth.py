"""Solve the prime-valuation equations on a finite prime/exponent domain."""
import argparse
from collections import Counter
from math import gcd, prod
from chains import primes_upto


class Solver:
    def __init__(self, bound, emax, ell):
        self.primes = primes_upto(bound)
        self.emax, self.ell = emax, ell
        self.nodes = self.hits = 0

    def domains(self):
        prime_product = prod(self.primes)
        domains = {}
        for p in self.primes:
            choices = []
            pp = value = 1
            for a in range(self.emax + 1):
                if a >= self.ell:
                    value += pp
                rem = value
                while rem > 1:
                    g = gcd(rem, prime_product)
                    if g == 1:
                        break
                    rem //= g
                if rem == 1:
                    flow = {} if not a else {p: -a}
                    v = value
                    for q in self.primes:
                        if v == 1:
                            break
                        while v % q == 0:
                            flow[q] = flow.get(q, 0) + 1
                            v //= q
                    choices.append((a, flow))
                pp *= p
            domains[p] = choices
        return domains

    @staticmethod
    def propagate(domains):
        while True:
            total_min, total_max = Counter(), Counter()
            extrema = {}
            for p, choices in domains.items():
                coords = {q for a, flow in choices for q in flow}
                variable = {}
                for q in coords:
                    values = [flow.get(q, 0) for a, flow in choices]
                    low, high = min(values), max(values)
                    total_min[q] += low
                    total_max[q] += high
                    variable[q] = (low, high)
                extrema[p] = variable
            for q in domains:
                if not total_min[q] <= (q == 2) <= total_max[q]:
                    return False
            changed = False
            for p, choices in domains.items():
                limits = [(q, (q == 2) - total_max[q] + high, (q == 2) - total_min[q] + low)
                          for q, (low, high) in extrema[p].items()]
                kept = [(a, flow) for a, flow in choices
                        if all(lower <= flow.get(q, 0) <= upper for q, lower, upper in limits)]
                if not kept:
                    return False
                if len(kept) < len(choices):
                    domains[p] = kept
                    changed = True
            if not changed:
                return True

    def visit(self, domains):
        self.nodes += 1
        if not self.propagate(domains):
            return
        active = [(len(opts), p) for p, opts in domains.items() if len(opts) > 1]
        if not active:
            factors = [(p, choices[0][0]) for p, choices in domains.items() if choices[0][0]]
            n = prod(p**a for p, a in factors)
            s = prod(1 + sum(p**j for j in range(self.ell, a+1)) for p, a in factors)
            if s != 2*n:
                raise ArithmeticError((n, s))
            self.hits += 1
            print(f"HIT ell={self.ell} n={n} factors={factors}", flush=True)
            return
        _, p = min(active)
        for option in domains[p]:
            self.visit({**domains, p: [option]})

    def run(self):
        domains = self.domains()
        count = sum(len(v) for v in domains.values())
        self.visit(domains)
        print(f"ell={self.ell} max_p={self.primes[-1]} emax={self.emax} options={count} nodes={self.nodes} hits={self.hits}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("emax", type=int)
    parser.add_argument("--ell-min", type=int, default=2)
    parser.add_argument("--ell-max", type=int)
    args = parser.parse_args()
    for ell in range(args.ell_min, (args.ell_max or args.emax) + 1):
        Solver(args.bound, args.emax, ell).run()
