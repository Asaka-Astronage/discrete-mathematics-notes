"""Exact integer comparison on structured normalized Rademacher vectors."""
import argparse
from functools import cache
from math import comb, gcd, isqrt

BITS = 96
SCALE = 1 << BITS


@cache
def root(d):
    return isqrt(d << (2 * BITS))


@cache
def signs(m):
    return [(m-2*j, comb(m, j)) for j in range(m+1)]


@cache
def flat_total(n):
    return sum(abs(s)**3*c for s, c in signs(n))


C_LO = 5*root(3) - 6*(root(2)+1)
C_HI = 5*(root(3)+1) - 6*root(2)


def bounds(n, m, total, d, w):
    """Endpoints times SCALE for (M_n-F)/Delta, as numerator/denominator."""
    delta_num = n*w - d*d
    if not delta_num:
        return None
    flat_term = flat_total(n) * d*d
    other_term = (total << (n-m)) * n*n
    denom = (n * delta_num) << n
    lower = flat_term*root(n) - other_term*(root(d)+1)
    upper = flat_term*(root(n)+1) - other_term*root(d)
    return lower, upper, denom


class Results:
    def __init__(self):
        self.rows = {}

    def add(self, n, m, total, d, w, label):
        row = self.rows.setdefault(n, [0, 0, None])
        out = bounds(n, m, total, d, w)
        if out is None:
            row[1] += 1
            return
        low, high, denom = out
        if low <= C_HI*denom:
            raise ArithmeticError(("negative or unresolved", n, label, out))
        row[0] += 1
        if row[2] is None or low*row[2][2] < row[2][0]*denom:
            row[2] = low, high, denom, label

    def report(self):
        for n, (count, flat, best) in sorted(self.rows.items()):
            low, high, den, label = best
            print(n, count, flat, "minimum lower bound rounded down to 1e-9:",
                  (low*10**9)//(SCALE*den), "vector:", label)


def two_levels(last, height):
    results = Results()
    ratios = [(p, q) for q in range(2, height+1) for p in range(1, q) if gcd(p,q)==1]
    for m in range(1, last+1):
        for n in range(max(4,m), last+1):
            results.add(n,m,flat_total(m),m,m,((1,m),))
        for k in range(1, m):
            l = m-k
            for p, q in ratios:
                total = sum(c*f*abs(p*s+q*t)**3 for s,c in signs(k) for t,f in signs(l))
                d = k*p*p + l*q*q
                w = k*p**4 + l*q**4
                for n in range(max(4,m), last+1):
                    results.add(n,m,total,d,w,((p,k),(q,l)))
    results.report()


def grid(last, height):
    results = Results()
    # If k coordinates are negative the sum is sum(weights)-2*subset_sum.
    # Carry the exact subset-sum multiplicities down the sorted tuple tree.
    def extend(weights, counts, sum_w, d, w, divisor):
        m = len(weights)
        if divisor == 1:
            total = sum(c*abs(sum_w-2*i)**3 for i,c in enumerate(counts))
            for n in range(max(4,m), last+1):
                results.add(n,m,total,d,w,weights)
        if m < last:
            for t in range(weights[-1] if weights else 1, height+1):
                nxt = counts + [0]*t
                for i,c in enumerate(counts):
                    nxt[i+t] += c
                extend(weights+(t,), nxt, sum_w+t, d+t*t, w+t**4, gcd(divisor,t))
    extend((),[1],0,0,0,0)
    results.report()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["two","grid"])
    ap.add_argument("n", type=int)
    ap.add_argument("height", type=int)
    args = ap.parse_args()
    (two_levels if args.mode == "two" else grid)(args.n,args.height)
