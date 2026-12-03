"""Target odd powers close to the necessary unit-weight transition in PHASE.md."""
from decimal import Decimal, localcontext, ROUND_FLOOR
import heapq
import json
from math import log, log1p, pi
from random import Random
from certify import primes_to, tie_residue

SEED = 1463901
PI = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986")


def fast_distance(s):
    target = log(8*s)
    c = pi*pi/2
    x = c/target
    for _ in range(3):
        x -= (c/x + log1p(x/4) - target) / (1/(4+x) - c/(x*x))
    L = x*s
    return abs(L - (2*round((L-1)/2)+1))


def accurate_center(s):
    with localcontext() as ctx:
        ctx.prec = 80
        target = Decimal(8*s).ln()
        c = PI*PI/2
        x = c/target
        for _ in range(6):
            x -= (c/x + (1+x/4).ln() - target) / (1/(4+x) - c/(x*x))
        L = x*s
        odd = 2*int((L/2).to_integral_value(rounding=ROUND_FLOOR)) + 1
        return odd, abs(L-odd)


def main():
    rng = Random(SEED)
    draws = 200000
    sampled = (2*rng.randrange(5_000_000, 500_000_000_000)+1 for _ in range(draws))
    picked = heapq.nsmallest(1024, sampled, key=fast_distance)
    indices = {s+j for s in picked for j in (-2, 0, 2)}
    for base in (2, 3, 10):
        for j in range(8, 160, 5):
            c = base**j
            if 10**7 < c < 10**49:
                indices.update(((c//2)*2+d) for d in (-3,-1,1,3))
    for j in range(7, 49):
        indices.add(2*rng.randrange(10**j//2, 10**j)+1)
    primes = primes_to(5003)
    checked = max_prime = 0
    closest = None
    for s in sorted(indices):
        m = 3*s-2
        l0, distance = accurate_center(s)
        for exponent in range(l0-4, l0+5, 2):
            for p in primes:
                residue = tie_residue(m, s, 1, exponent, p)
                if residue:
                    break
            else:
                raise ArithmeticError(f"unresolved {(m, s, exponent)}")
            checked += 1
            max_prime = max(max_prime, p)
            if exponent == l0 and (closest is None or distance < closest[0]):
                closest = distance, s, exponent, p, residue
    distance,s,exponent,p,residue = closest
    print(json.dumps(dict(seed=SEED, prescreen_draws=draws, precise_indices=len(indices),
                          tested_triples=checked, max_prime=max_prime, max_m=str(3*max(indices)-2),
                          closest=dict(s=str(s), m=str(3*s-2), l=str(exponent),
                                       abs_distance=str(distance), prime=p, nonzero_residue=residue))))


if __name__ == "__main__":
    main()
