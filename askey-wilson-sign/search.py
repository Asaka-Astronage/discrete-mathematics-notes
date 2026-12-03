"""Exact search for Cho 5.11. All coefficients are integers.

A polynomial is grouped by (deg A, deg C). Each remaining q-polynomial
is stored at q=2**BITS. A certified upper bound on the sum of absolute
coefficients guarantees unique balanced-digit recovery.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import json


BITS = 256
RADIX = 1 << BITS
HALF = RADIX // 2


def digits(value):
    """Balanced digits, including internal zeros."""
    while value:
        digit = value % RADIX
        if digit >= HALF:
            digit -= RADIX
        yield digit
        value = (value - digit) >> BITS


class Poly:
    def __init__(self, data, bound):
        if bound >= HALF:
            raise ArithmeticError("Coefficient bound too large. Increase BITS.")
        self.data = {k: v for k, v in data.items() if v}
        if bound.bit_length() > BITS // 2:
            bound = sum(abs(d) for v in self.data.values() for d in digits(v))
        self.bound = bound

    def __neg__(self):
        return Poly({k: -v for k, v in self.data.items()}, self.bound)

    def __add__(self, other):
        result = self.data.copy()
        for k, v in other.data.items():
            result[k] = result.get(k, 0) + v
        return Poly(result, self.bound + other.bound)

    def __mul__(self, other):
        result = {}
        for (a, c), u in self.data.items():
            for (b, d), v in other.data.items():
                k = (a+b, c+d)
                result[k] = result.get(k, 0) + u*v
        return Poly(result, self.bound * other.bound)

    def times_d(self, e):
        result = self.data.copy()
        for (a, c), v in self.data.items():
            k = (a+1, c+1)
            result[k] = result.get(k, 0) - (v << (BITS*e))
        return Poly(result, self.bound * 2)

    def divide_d(self, e):
        """Exact division by 1-ACq**e, or None. Work by ascending A degree."""
        if not self.data:
            raise ValueError("zero handled separately")
        maximum = max(a for a, c in self.data)
        rem = self.data.copy()
        quotient = {}
        for a in range(maximum):
            for k in [k for k in rem if k[0] == a]:
                v = rem.pop(k)
                if v:
                    quotient[k] = v
                    j = (a+1, k[1]+1)
                    rem[j] = rem.get(j, 0) + (v << (BITS*e))
        # Each individual slice is a sum of shifted original slices on one
        # diagonal, so its coefficient norm never exceeds self.bound.
        if any(rem.values()):
            return None
        return Poly(quotient, self.bound * max(1, maximum))

    def signs(self):
        low, high = 0, 0
        for (a, c), v in self.data.items():
            for q, d in enumerate(digits(v)):
                if d < 0 and not low:
                    low = (a, c, q, d)
                if d > 0 and not high:
                    high = (a, c, q, d)
                if low and high:
                    return low, high
        return low, high


ONE = Poly({(0, 0): 1}, 1)
ZERO = Poly({}, 0)


class Rat:
    """Denominator is a multiset of irreducibles D_e=1-ACq**e."""
    def __init__(self, p, den=None):
        den = Counter(den or {})
        if not p.data:
            den.clear()
        # Substitution q=1 sends RADIX to 1 modulo RADIX-1.
        # A nonzero residue at A=C=q=1 rules out every D_e at once.
        if den and sum(p.data.values()) % (RADIX-1) == 0:
            for e, power in tuple(den.items()):
                for _ in range(power):
                    quotient = p.divide_d(e)
                    if quotient is None:
                        break
                    p = quotient
                    den[e] -= 1
                if den[e] == 0:
                    del den[e]
        self.p, self.den = p, den

    def __neg__(self):
        return Rat(-self.p, self.den)

    def __mul__(self, other):
        return Rat(self.p * other.p, self.den + other.den)

    def __add__(self, other):
        den = self.den | other.den
        def lift(x):
            p = x.p
            for e in (den-x.den).elements():
                p = p.times_d(e)
            return p
        return Rat(lift(self) + lift(other), den)


UNIT, NIL = Rat(ONE), Rat(ZERO)


@lru_cache(None)
def recurrence_weight(j):
    assert j >= 1
    qint = ((RADIX**j-1)//(RADIX-1))
    u = RADIX**(j-1)
    p = Poly({(0, 0): qint, (1, 0): qint*u, (0, 1): qint*u,
              (1, 1): qint*u*u}, 4*j)
    if j == 1:
        return Rat(p, [1])
    return Rat(p.times_d(j-2), [2*j-3, 2*j-1])


@lru_cache(None)
def entry(r, k):
    if k < 0 or r < k or (r-k) % 2:
        return NIL
    if r == k:
        return UNIT
    return entry(r-1, k-1) + -(recurrence_weight(r-1) * entry(r-2, k))


@lru_cache(maxsize=160)
def minor(rows, cols):
    if not rows:
        return UNIT
    # Expand at the smallest row, which often has triangular zeros.
    value = NIL
    for j, k in enumerate(cols):
        if k > rows[0]:
            break
        term = entry(rows[0], k) * minor(rows[1:], cols[:j] + cols[j+1:])
        value = value + (-term if j % 2 else term)
    return value


@lru_cache(maxsize=8)
def flag(rows, parity):
    cols = tuple(range(parity, parity+2*len(rows), 2))
    value = minor(rows, cols)
    return value, value.p.signs()


@lru_cache(None)
def flag_signs(rows, parity):
    return flag(rows, parity)[1]


def check(rows):
    n = len(rows)
    even = tuple(r for r in rows if r % 2 == 0)
    if len(even) != (n+1)//2:
        return "zero", None
    odd = tuple(r for r in rows if r % 2)
    sa = flag_signs(even, 0)
    sb = flag_signs(odd, 1)
    if not any(sa) or not any(sb):
        return "zero", None
    if all(sa) or all(sb):
        value = flag(even, 0)[0] * flag(odd, 1)[0]
        low, high = value.p.signs()
        if low and high:
            # Undo the separate row and column reorderings.
            row_inv = sum(x < y for x in odd for y in even)
            col_inv = sum(x < y for x in range(1,n,2) for y in range(0,n,2))
            sign = (-1)**(row_inv+col_inv)
            return "mixed", {"witness_terms_ACq": [(*t[:3], sign*t[3]) for t in (low,high)],
                             "den_exponents": sorted(value.den.elements())}
    # If both factors are sign-coherent, their nonzero product at (1,1,1)
    # precludes new cancellations against the binomial denominator.
    return "uniform", None


def run(n, width, start_width=0):
    stats = Counter()
    for rows in combinations(range(n+width), n):
        if rows[-1] < n-1+start_width:
            continue
        status, witness = check(rows)
        stats[status] += 1
        if status == "mixed":
            part = [v-i for i, v in reversed(tuple(enumerate(rows)))]
            print(json.dumps(dict(n=n, partition=part, **witness)), flush=True)
            return False
    total = comb(n+width, n) - (comb(n+start_width-1,n) if start_width else 0)
    assert sum(stats.values()) == total
    print(json.dumps(dict(n=n, first_part=[start_width,width], total=total, **stats)), flush=True)
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, nargs="+", required=True)
    ap.add_argument("--width", type=int, required=True)
    ap.add_argument("--min-width", type=int, default=0)
    args = ap.parse_args()
    for n in args.n:
        if not run(n, args.width, args.min_width):
            raise SystemExit(1)
