"""An exact symbolic certificate for all fibers of bounded n-1-2*des(pi).

Each variable counts the coordinates in the exclusive part of one laminar set.
Monomials are encoded as integer keys using carry-free exponent blocks.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from math import factorial
import argparse
import json
import time


@cache
def trees(size):
    """All unlabelled rooted trees with size vertices, as tuples of children."""
    if size==1:
        return ((),)
    def multisets(total, lower):
        if total==0:
            yield ()
            return
        for n in range(max(1,lower[0]),total+1):
            for i,tree in enumerate(trees(n)):
                if (n,i)>=lower:
                    for rest in multisets(total-n,(n,i)):
                        yield (tree,)+rest
    return tuple(multisets(size-1,(1,0)))


def structure(tree):
    """Preorder subtree intervals including their left endpoint."""
    ends=[]
    def visit(node):
        i=len(ends)
        ends.append(0)
        for child in node:
            visit(child)
        ends[i]=len(ends)
    visit(tree)
    return ends


@cache
def numerators(y,k):
    """Coefficients of a*prod_{s=k+1}^{y-1}(a+s), ordered by degree."""
    if not y:
        return (1,)
    p=[0,1]
    for v in range(k+1,y):
        p=[x*v+t for x,t in zip(p+[0],[0]+p)]
    return tuple(p)


def polynomials(tree):
    ends=structure(tree)
    e=len(ends)
    bits=(2*e).bit_length()
    one=factorial(e)
    rows=[defaultdict(int) for _ in range(e//2+1)]
    y=[0]*e

    def monomials(i,j,key,factor,denom):
        if i==e:
            assert one%denom==0
            rows[j][key]+=factor*(one//denom)
            return
        for k in range(y[i]//2+1):
            div=denom*factorial(k)*factorial(y[i]-2*k)
            for a,value in enumerate(numerators(y[i],k)):
                if value:
                    monomials(i+1,j+k,key+(a<<(bits*i)),factor*value,div)

    def allocations(i,remaining):
        # In reverse preorder, the descendants of i already have assigned totals.
        if i<0:
            if remaining==0:
                monomials(0,0,0,1,1)
            return
        smallest=max(0,ends[i]-i-sum(y[i+1:ends[i]]))
        for count in range(smallest if i else max(smallest,remaining),remaining+1):
            y[i]=count
            allocations(i-1,remaining-count)
    allocations(e-1,e)
    return rows


def difference(a,b,c):
    diff=defaultdict(int)
    terms=list(b.items())
    for i,(x,s) in enumerate(terms):
        diff[2*x]+=s*s
        for m in range(i):
            y,t=terms[m]
            diff[x+y]+=2*s*t
    for x,s in a.items():
        for y,t in c.items():
            diff[x+y]-=s*t
    return diff


def verify(e, selected=None):
    peak=total=checks=terms=0
    start=time.monotonic()
    for i,tree in enumerate(trees(e)):
        if selected is not None and i!=selected:
            continue
        rows=polynomials(tree)
        for j in range(1,len(rows)-1):
            diff=difference(*rows[j-1:j+2])
            if any(x<0 for x in diff.values()):
                key=next(k for k,v in diff.items() if v<0)
                raise ValueError(dict(e=e,index=i,tree=tree,j=j,key=key,value=diff[key]))
            checks+=1
            terms+=sum(x!=0 for x in diff.values())
            peak=max(peak,len(diff))
        total+=1
    return dict(excess=e,trees=total,inequalities=checks,positive_monomials=terms,
                max_dictionary=peak,seconds=round(time.monotonic()-start,2))


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('max_e',type=int)
    cli.add_argument('--min-e',type=int,default=1)
    cli.add_argument('--tree',type=int,default=None)
    args=cli.parse_args()
    for e in range(args.min_e,args.max_e+1):
        print(json.dumps(verify(e,args.tree)),flush=True)
