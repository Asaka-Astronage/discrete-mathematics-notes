"""Independent search over boxes in odd prime bases, exponent offsets, and ell."""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt, prod


def sieve(bound):
    table = bytearray(b"\x01")*(bound+1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(bound)+1):
        if table[p]:
            table[p*p::p] = bytes((bound-p*p)//p+1)
    return tuple(p for p in range(3, bound+1, 2) if table[p])


PRIMES = sieve(100001)
SMALL = (2, *PRIMES[:167])


def up(q):
    i = bisect_left(PRIMES, q)
    return PRIMES[i] if i < len(PRIMES) else q + (q % 2 == 0)


def down(q):
    if q <= PRIMES[-1]:
        i = bisect_right(PRIMES, q)
        return PRIMES[i-1] if i else 1
    return q - (q % 2 == 0)


@lru_cache(maxsize=150000)
def ratio(p, k, ell):
    # Evaluate p/(p-1) - (1/(p-1)-p^(-ell))/p^k, including the limits.
    if p is None:
        return 1, 1
    if k is None:
        return p, p-1
    pk = p**k
    if ell is None:
        return p*pk-1, (p-1)*pk
    pe = p**ell
    return pe*(p*pk-1)+p-1, (p-1)*pk*pe


@lru_cache(maxsize=30000)
def partial_factors(n):
    factors = []
    for q in SMALL:
        if q*q > n:
            break
        while n % q == 0:
            factors.append(q)
            n //= q
    if 1 < n <= SMALL[-1]**2:
        factors.append(n)
    return tuple(factors)


def bounds(box):
    prod_low = prod_high = den_low = den_high = 1
    ell, ell_tail, coords = box
    for p, hi, k, k_tail in coords:
        n, d = ratio(hi, k, None if ell_tail else ell)
        prod_low *= n
        den_low *= d
        n, d = ratio(p, None if k_tail else k, ell)
        prod_high *= n
        den_high *= d
    return prod_low - 2*den_low, prod_high - 2*den_high


def tighten(box):
    ell, ell_tail, coords = box
    axes = [list(x) for x in coords]
    prev = 1
    for x in axes:
        x[0] = up(max(x[0], prev+2))
        prev = x[0]
    num = den = 1
    for i, x in enumerate(axes):
        if num < 2*den:
            # (1-1/q)^h >= 1-h/q. With h later bases all at least q,
            # equality requires q < 2h/(2-num/den).
            cap = (2*(len(axes)-i)*den-1)//(2*den-num)
            x[1] = cap if x[1] is None else min(x[1],cap)
        a,b = ratio(x[0], None if x[3] else x[2], ell)
        num,den = num*a,den*b
    high = None
    for x in reversed(axes):
        if high is not None:
            x[1] = high-2 if x[1] is None else min(x[1], high-2)
        if x[1] is not None:
            x[1] = down(x[1])
            if x[1] < x[0]:
                return None
        high = x[1]
        if x[0] == high and high > PRIMES[-1] and not possible_prime(high):
            return None
    if not ell_tail:
        forced = Counter()
        for p, hi, k, k_tail in axes:
            if p == hi and not k_tail:
                s = 1 + p**ell * ((p**(k+1)-1)//(p-1))
                forced.update(partial_factors(s))
        if forced.pop(2, 0) > 1:
            return None
        for q, valuation in forced.items():
            places = [x for x in axes if x[0] <= q and (x[1] is None or q <= x[1])]
            if not places:
                return None
            if len(places) == 1:
                x = places[0]
                x[0] = x[1] = q
                if not x[3] and ell + x[2] < valuation:
                    return None
    return ell, ell_tail, tuple(tuple(x) for x in axes)


@lru_cache(maxsize=40000)
def possible_prime(q):
    if q <= PRIMES[-1]**2:
        for p in PRIMES:
            if p*p > q:
                break
            if q % p == 0:
                return False
        return True
    return all(pow(a,q-1,q) == 1 for a in (2,3,5,7))


def prefixes(width, selected=()):
    if len(selected) == min(width,3):
        yield selected
        return
    n = prod(selected)
    d = prod(q-1 for q in selected)
    h = width-len(selected)
    if n >= 2*d:
        raise ValueError("three odd bases are required before this limit can be reached")
    cap = (2*h*d-1)//(2*d-n)
    if cap > PRIMES[-1]:
        raise ValueError("extend prefix sieve")
    for q in PRIMES:
        if q > cap:
            break
        if (not selected or q>selected[-1]) and n*q**h > 2*d*(q-1)**h:
            yield from prefixes(width,selected+(q,))


def choose(box):
    ell, ell_tail, coords = box
    best_n, best_d, best = 0, 1, None
    if ell_tail:
        n = d = 1
        for p, _, k, _ in coords:
            a, b = ratio(p, k, ell)
            c, e = ratio(p, k, None)
            n *= a*e
            d *= b*c
        best_n, best_d, best = n, d, ("ell", 0)
    for i, (p, hi, k, k_tail) in enumerate(coords):
        if k_tail:
            a, b = ratio(p, None, ell)
            c, e = ratio(p, k, None if ell_tail else ell)
            n, d = a*e, b*c
            if n*best_d > d*best_n:
                best_n, best_d, best = n, d, ("k", i)
        if hi != p:
            endpoint = None if k_tail else k
            a, b = ratio(p, endpoint, ell)
            c, e = ratio(hi, endpoint, ell)
            n, d = a*e, b*c
            if n*best_d > d*best_n:
                best_n, best_d, best = n, d, ("p", i)
    return best


def run(width, max_nodes):
    counts = Counter()
    hits = []
    for special in range(width):
        stack = []
        for fixed in prefixes(width):
            lower = list(fixed)
            while len(lower) < width:
                lower.append(up(lower[-1]+2))
            axes = tuple((p, p if i<len(fixed) else None, int(i != special), True)
                         for i,p in enumerate(lower))
            stack.append((2, True, axes))
        while stack:
            counts["nodes"] += 1
            box = tighten(stack.pop())
            if counts["nodes"] > max_nodes:
                raise RuntimeError(f"incomplete at {box}, position {special}")
            if box is None:
                counts["infeasible"] += 1
                continue
            ell, ell_tail, coords = box
            low, high = bounds(box)
            if low >= 0 or high <= 0:
                if low == 0 and not ell_tail and all(x[1] is not None for x in coords):
                    hits.append((ell, tuple((x[1], x[2]) for x in coords)))
                if high == 0 and all(not x[3] for x in coords):
                    hits.append((ell, tuple((x[0], x[2]) for x in coords)))
                counts["inequality"] += 1
                continue
            kind, i = choose(box)
            if kind == "ell":
                stack.extend([(ell+1, True, coords), (ell, False, coords)])
                continue
            p, hi, k, move = coords[i]
            if kind == "k":
                parts = [(p, hi, k+2, True), (p, hi, k, False)]
            else:
                if hi is None:
                    cut = p if p < 25 else 2*p+1
                else:
                    cut = (p+hi)//2
                parts = [(cut+1, hi, k, move), (p, cut, k, move)]
            for x in parts:
                stack.append((ell, ell_tail, coords[:i] + (x,) + coords[i+1:]))
    print(f"width={width} {dict(counts)} equality_corners={hits}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("--max-nodes", type=int, default=50000000)
    args = parser.parse_args()
    run(args.width, args.max_nodes)
