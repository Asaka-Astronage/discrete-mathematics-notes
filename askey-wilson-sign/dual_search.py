"""Independent entry construction using Cho (3.2) and Jacobi complements."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import comb

from search import BITS, RADIX, NIL, ONE, Poly, Rat, UNIT, ZERO


@lru_cache(maxsize=220)
def tau(r,k):
    if k<0 or k>r or (r-k)%2:
        return ZERO
    if r==k:
        return ONE
    x = tau(r-1,k-1)
    shifted = Poly({(a,c):v<<(2*c*BITS) for (a,c),v in x.data.items()},x.bound)
    qint = (RADIX**(k+1)-1)//(RADIX-1)
    scale = Poly({(0,0):qint,(0,1):qint,(1,0):qint*RADIX**k,
                  (1,1):qint*RADIX**k},4*(k+1))
    return shifted + scale*tau(r-1,k+1)


@lru_cache(maxsize=160)
def moment(r,k):
    if k>r or (r-k)%2:
        return NIL
    return Rat(tau(r,k),range(2*k+1,r+k,2))


@lru_cache(maxsize=64)
def minor(rows,cols):
    if not rows:
        return UNIT
    out=NIL
    for j,k in enumerate(cols):
        if k>rows[0]:
            break
        term=moment(rows[0],k)*minor(rows[1:],cols[:j]+cols[j+1:])
        out=out+(-term if j%2 else term)
    return out


def run(n,w):
    # Use a single n x w box, including shapes with first part smaller than w.
    dim=n+w
    sets=[tuple(range(n+(p-n)%2,dim,2)) for p in [0,1]]
    stats=Counter()
    @lru_cache(None)
    def signs(p,cols):
        value=minor(sets[p],cols)
        lo,hi=value.p.signs()
        # Cross-check all exponents against the reflection proof (1).
        expected=sorted(r+s-1 for s in cols for r in range(s+2,dim,2) if r not in cols)
        if lo or hi:
            assert sorted(value.den.elements())==expected, (n,w,p,cols,expected,value.den)
        return bool(lo),bool(hi)
    for holes in combinations(range(dim),w):
        cols=[tuple(k for k in holes if k%2==p) for p in [0,1]]
        if any(len(a)!=len(b) for a,b in zip(sets,cols)):
            stats["zero"]+=1
            continue
        pattern=[signs(p,cols[p]) for p in [0,1]]
        if any(not any(s) for s in pattern):
            stats["zero"]+=1
        elif any(all(s) for s in pattern):
            value=minor(sets[0],cols[0])*minor(sets[1],cols[1])
            if all(value.p.signs()):
                print(json.dumps(dict(n=n,w=w,holes=holes,mixed=True)),flush=True)
                return False
            stats["uniform"]+=1
        else:
            stats["uniform"]+=1
    assert sum(stats.values())==comb(dim,w)
    print(json.dumps(dict(n=n,first_part=[0,w],total=sum(stats.values()),**stats)),flush=True)
    return True


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--n",type=int,nargs="+",required=True)
    ap.add_argument("--width",type=int,required=True)
    args=ap.parse_args()
    for n in args.n:
        if not run(n,args.width):
            raise SystemExit(1)
