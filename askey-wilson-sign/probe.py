"""Explore large balanced parity blocks at positive rational parameters.

Rows of the signed coefficient matrix are scaled by their predicted row
denominators. For each block the remaining denominator sign is the sign of
the spectral Vandermonde. Positive sampling tests necessary conditions only.
"""
import argparse
import json
import random
from fractions import Fraction as F
from math import gcd, lcm


def det_sign(mat):
    """Fraction-free Bareiss with row pivots, integer inputs."""
    m = [r[:] for r in mat]
    sign, previous = 1, 1
    for j in range(len(m)-1):
        if not m[j][j]:
            pivot = next((i for i in range(j+1,len(m)) if m[i][j]), None)
            if pivot is None:
                return 0
            m[j], m[pivot] = m[pivot], m[j]
            sign = -sign
        v = m[j][j]
        for i in range(j+1,len(m)):
            w = m[i][j]
            for k in range(j+1,len(m)):
                m[i][k] = (v*m[i][k] - w*m[j][k]) // previous
        previous = v
    end = m[-1][-1]
    return sign * ((end > 0) - (end < 0))


def signed_rows(A, C, q, N, max_k):
    t = A*C
    polys = [[F(1)] + [F(0)]*max_k, [F(0),F(1)] + [F(0)]*(max_k-1)]
    for j in range(1,N):
        b = (1-q**j)/(1-q) * (1+A*q**(j-1))*(1+C*q**(j-1))/(1-t*q**(2*j-1))
        if j > 1:
            b *= (1-t*q**(j-2))/(1-t*q**(2*j-3))
        polys.append([a + b*z for a,z in zip([F(0)]+polys[-1][:-1],polys[-2])])
    values = {}
    for r, row in enumerate(polys):
        p = r%2
        row = row[p::2]
        common = lcm(*(v.denominator for v in row))
        row = [int(v*common) for v in row]
        divisor = gcd(*row)
        if divisor:
            row = [v//divisor for v in row]
        dsign = (-1)**sum(t*q**e > 1 for e in range(r+p-1,2*r-2,2))
        values[r] = [dsign*v for v in row]
    return values


def probe(A,C,q,N,max_m,trials,seed):
    rng = random.Random(seed)
    rows = signed_rows(A,C,q,N,2*max_m-1)
    t = A*C
    count = 0
    for p in [0,1]:
        ordered = sorted(range(p,N+1,2),key=lambda r:q**(-r)+t*q**(r-1),reverse=q>1)
        for m in range(1,min(max_m,len(ordered))+1):
            tests = {tuple(ordered[i:i+m]) for i in range(len(ordered)-m+1)}
            for _ in range(trials):
                ids = sorted(rng.sample(range(len(ordered)),m))
                tests.add(tuple(ordered[i] for i in ids))
            for subset in sorted(tests):
                s = det_sign([rows[r][:m] for r in subset])
                count += 1
                if s != 1:
                    return dict(A=str(A),C=str(C),q=str(q),sign=s,rows=subset,tested=count)
    return dict(A=str(A),C=str(C),q=str(q),tested=count,all_positive=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--N", type=int, default=42)
    ap.add_argument("--rank", type=int, default=7)
    ap.add_argument("--trials", type=int, default=12)
    args = ap.parse_args()
    for q in [F(2),F(1,2),F(3,2)]:
        for exponent in [0,4,14,26,41,60]:
            for a in [-2,5]:
                A = q**a
                C = F(5,7)*q**(-exponent-a)
                result = probe(A,C,q,args.N,args.rank,args.trials,2729)
                print(json.dumps(result),flush=True)
                if "rows" in result:
                    raise SystemExit(1)
