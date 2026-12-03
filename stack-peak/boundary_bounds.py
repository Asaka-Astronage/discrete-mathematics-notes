"""Coefficient-ratio certificates at bounded distance from maximum possible degree."""
from functools import cache
from itertools import accumulate, product
from math import comb, factorial
import json


@cache
def one(b, odd, limit):
    """Coefficient t below the top term of one factor, divided by its top term.
    Scale all entries by (2*limit+1)! to keep the computations integral.
    """
    scale=factorial(2*limit+1)
    values=[scale]
    for t in range(1,limit+1):
        num=values[-1]*(b-t+1)*(b-t+2)
        den=(2*t+odd-1)*(2*t+odd)
        assert num%den==0
        values.append(num//den)
    return values


def three(b,parity,u):
    level=(u-sum(parity))//2
    if level<0:
        raise ValueError('degree is above the product support')
    limit=level+1
    row=[1]+[0]*limit
    for number,odd in zip(b,parity):
        leaf=one(number,odd,limit)
        row=[sum(row[i]*leaf[t-i] for i in range(t+1)) for t in range(limit+1)]
    # previous, current, following coefficient
    return row[level+1],row[level],row[level-1] if level else 0


@cache
def simplex(dim,degree):
    if dim==0:
        return ((),)
    return tuple((i,)+x for i in range(degree+1) for x in simplex(dim-1,degree-i))


def differences(values,dim):
    output=values
    for j in range(dim):
        updated={}
        for x in output:
            updated[x]=sum((-1)**(x[j]-i)*comb(x[j],i)*output[x[:j]+(i,)+x[j+1:]]
                           for i in range(x[j]+1))
        output=updated
    return output


def certify(u):
    if not 4<=u<=9:
        raise ValueError("this certificate covers four factors and 4 <= U <= 9")
    r=4
    c=u*(u-1)
    depth=10
    threshold=1
    stats=[0,0,0]
    for parity in product((0,1),repeat=r):
        if (u-sum(parity))%2 or sum(parity)>u:
            continue
        level=(u-sum(parity))//2
        degree=2*level+2
        weights=list(range(r,0,-1))
        target=level+threshold
        origins=[x for x in simplex(r,target) if
                 (surplus:=sum(i*j for i,j in zip(x,weights))-target)>=0 and
                 all(not i or surplus<j for i,j in zip(x,weights))]
        @cache
        def val(x):
            b=tuple(accumulate(x)); k=sum(b)-level; D=(k+1)*(k+2)
            lo,mid,hi=three(b,parity,u)
            return 2*c*D*mid-c*c*lo-D*D*hi
        def inspect(start,basis,steps):
            indices=simplex(r,degree)
            table={x:val(tuple(start[i]+sum(x[h]*basis[h][i] for h in range(r))
                               for i in range(r))) for x in indices}
            deriv=differences(table,r)
            bad=[x for x,n in deriv.items() if n<0]
            if not bad:
                stats[0]+=1; stats[1]+=len(table); stats[2]+=sum(v>0 for v in deriv.values())
                return None
            offending=max(bad,key=lambda x:(sum(x),sum(i>0 for i in x)))
            support=sorted((i for i in range(r) if offending[i]),key=lambda i:-offending[i])
            if steps==0 or len(support)<2:
                return dict(ok=False,u=u,c=c,parity=parity,start=start,basis=basis,
                            max_order=sum(offending),example=offending)
            i,j=support[:2]
            middle=tuple(a+b for a,b in zip(basis[i],basis[j]))
            for h in (i,j):
                sub=list(basis); sub[h]=middle
                fail=inspect(start,sub,steps-1)
                if fail:return fail
            return None
        for start in origins:
            basis=[tuple(int(h==j) for j in range(r)) for h in range(r)]
            fail=inspect(start,basis,depth)
            if fail:return fail
        val.cache_clear()
    return dict(ok=True,u=u,c=c,threshold=threshold,certified_cones=stats[0],differences=stats[1],
                positive=stats[2])


if __name__=='__main__':
    for u in range(4,10):
        report=certify(u)
        if not report['ok']:
            raise ValueError(report)
        print(json.dumps(report),flush=True)
