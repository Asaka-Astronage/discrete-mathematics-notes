"""Independent polar-form verifier for the finite odd dimensions in PROOF.md §6.

A homogeneous polynomial has nonnegative coefficients precisely when its
symmetric multilinear form is nonnegative on multisets of coordinate rays.
No monomial encoding or polynomial multiplication is used in this verifier.
"""
from functools import cache
from itertools import combinations_with_replacement
from math import gcd, isqrt, lcm
from operator import mul
from fractions import Fraction
import sys


@cache
def raysigns(v):
    # First sign positive. Duplicate the partial sums for every subsequent
    # weight; the same sign pattern occupies the same position for all rays.
    data = [v[0]]
    for x in v[1:]:
        data = [a+x for a in data] + [a-x for a in data]
    return tuple(data)


def inner(a,b):
    return sum(map(mul,a,b))


def setup(n):
    factor = 256*n*2**n
    beta = 1 + isqrt((256*7)**2 * n)//40
    raw = 2*sum(abs(s)**3 for s in raysigns((1,)*n))
    ca = 256*raw + beta*2**n
    cb = n*beta*2**n
    return factor,ca,cb


def ray_test(vs, constants):
    factor,ca,cb = constants
    n = len(vs)
    flat = next((i for i,v in enumerate(vs) if len(set(v))==1),None)
    proj = [raysigns(v) for v in vs]
    l = lcm(*(v[0] for v in vs))
    weights = [l//v[0] for v in vs]
    orient = []
    for ss in zip(*proj):
        s = ss[flat] if flat is not None else 0
        if not s:
            s = inner(ss,weights)
        orient.append(-1 if s<0 else 1)
    signed = [tuple(map(mul,p,orient)) for p in proj]
    neg = [tuple(max(0,-x) for x in p) for p in signed]
    dot = [[inner(v,w) for w in vs] for v in vs]
    hs = 128
    h = [hs*sum(v) if flat is not None else isqrt(n*dot[i][i]*hs**2)
         for i,v in enumerate(vs)]

    @cache
    def cubic(t):
        i,j,k=t
        return (inner(map(mul,signed[i],signed[j]),signed[k])
                + 2*inner(map(mul,neg[i],neg[j]),neg[k]))

    @cache
    def quartic(t):
        i,j,k,l=t
        paired=dot[i][j]*dot[k][l]+dot[i][k]*dot[j][l]+dot[i][l]*dot[j][k]
        pointwise=inner(map(mul,vs[i],vs[j]),map(mul,vs[k],vs[l]))
        return ca*paired - 3*cb*pointwise

    quad = [[n*hs**2*dot[i][j]+h[i]*h[j] for j in range(n)] for i in range(n)]
    masks=[(i,j,tuple(k for k in range(5) if k!=i and k!=j))
           for i in range(5) for j in range(i+1,5)]
    positive_scale=4*hs*2**(n-1)
    negative_scale=3*factor
    try:
        for t in combinations_with_replacement(range(n),5):
            pos=sum(h[t[i]]*quartic(t[:i]+t[i+1:]) for i in range(5))
            neg_term=sum(quad[t[i]][t[j]]*cubic((t[a],t[b],t[c]))
                         for i,j,(a,b,c) in masks)
            if positive_scale*pos < negative_scale*neg_term:
                return False
        return True
    finally:
        cubic.cache_clear()
        quartic.cache_clear()


def verify(n):
    const=setup(n)
    stack=[tuple((1,)*k+(0,)*(n-k) for k in range(1,n+1))]
    tested=0
    while stack:
        rays=stack.pop()
        tested+=1
        if ray_test(rays,const):
            continue
        corners=[tuple(Fraction(x,v[0]) for x in v) for v in rays]
        _,i,j=max((sum((x-y)**2 for x,y in zip(a,b)),i,j)
                  for i,a in enumerate(corners) for j,b in enumerate(corners[:i]))
        middle=[x+y for x,y in zip(corners[i],corners[j])]
        den=lcm(*(x.denominator for x in middle))
        ints=[int(x*den) for x in middle]
        ray=tuple(x//gcd(*ints) for x in ints)
        for pos in (j,i):
            stack.append(rays[:pos]+(ray,)+rays[pos+1:])
    print(f"n={n}, all {tested} cones verified by polarization",flush=True)


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or [5,7,9,11]):
        verify(n)
