"""Standard-library verifier of the finite remainder of the three-prime theorem."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt


def sieve(n):
    flags = bytearray([1])*(n+1)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(3, n+1, 2) if flags[p]]


@lru_cache(maxsize=25000)
def value(p, a, ell):
    if a is None:
        return Fraction(p,p-1)
    return Fraction(1+sum(p**j for j in range(ell,a+1)),p**a)


def pair(p, q, b, c, ell, target, stats):
    # The two exponent axes consist of singletons or infinite upward tails.
    stack = [(b,c,True,True)]
    while stack:
        b,c,b_tail,c_tail = stack.pop()
        stats["boxes"] += 1
        pl, ql = value(p,b,ell), value(q,c,ell)
        pu = value(p,None,ell) if b_tail else pl
        qu = value(q,None,ell) if c_tail else ql
        if pl*ql == target:
            raise ArithmeticError(f"HIT ell={ell} odd part={p}^{b}*{q}^{c}, target={target}")
        if pl*ql > target or pu*qu <= target:
            # Equality at a finite upper corner was just checked at the lower
            # corner. Any infinite upper coordinate is strictly unattainable.
            continue
        if b_tail and (not c_tail or pu/pl >= qu/ql):
            stack.extend([(b+1,c,True,c_tail),(b,c,False,c_tail)])
        else:
            stack.extend([(b,c+1,b_tail,True),(b,c,b_tail,False)])


def run():
    max_h = 511
    global_prime_bound = (2*max_h+3)*(max_h+2)+1
    assert global_prime_bound < 2**20
    assert 49*256**3 < 1024**3 and 7*2**79 < 2**82
    primes = sieve(global_prime_bound)
    total = Counter()
    for ell in range(2,82):
        stats = Counter()
        for a in range(ell,min(2*ell-2,ell+8)+1):
            stats["a"] += 1
            H = 2**(a+1-ell)-1
            assert H <= max_h
            max_prime = (2*H+3)*(H+2)+1
            D = 2**(a+1)
            R = D-2**ell+1
            rem = R
            factors = {}
            for p in primes:
                if p > max_prime or p*p > rem:
                    break
                while rem % p == 0:
                    factors[p] = factors.get(p,0)+1
                    rem //= p
            if rem > max_prime:
                # Either a remaining prime is too large, or all its prime
                # factors are too large (trial division reached the cap).
                continue
            if rem > 1:
                factors[rem] = factors.get(rem,0)+1
            if len(factors) > 2 or (len(factors)==1 and sum(factors.values())==1):
                continue
            target = Fraction(D,R)
            def examine(p,q):
                stats["pairs"] += 1
                low = ell + (ell >= 5)  # no offset zero from ell=5 onwards
                pair(p,q,max(low,factors[p]),max(low,factors.get(q,0)),ell,target,stats)
            if len(factors) == 2:
                p,q = sorted(factors)
                examine(p,q)
            else:
                p, = factors
                for q in primes:
                    if q > max_prime:
                        break
                    if q != p and min(p,q) < 1024:
                        examine(p,q)
        total.update(stats)
        print(f"ell={ell} {dict(stats)} hits=0")
    print(f"TOTAL {dict(total)} hits=0")
    assert total == Counter(a=684, pairs=1195, boxes=1277)


if __name__ == "__main__":
    run()
