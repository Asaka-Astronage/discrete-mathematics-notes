"""Certify all lengths of increasing maximum suffixes, for bounded prefix length."""
from functools import cache
from math import comb
import argparse
import json

from profiles import Encoding
from matchings import unpack


@cache
def falling(x, degree):
    value=1
    for j in range(degree):
        value*=x-j
    return value


def decode(state,enc):
    terms=[]
    a=0
    while state:
        for b,count in enumerate(unpack(state & enc.low,enc.w)):
            if count: terms.append((a,b,count))
        a+=1
        state >>= enc.stride
    return terms


def forward(row):
    ans=[]
    while row:
        ans.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return ans


def certify(m,terms):
    d=min(a for a,b,_ in terms if b==0)
    degree=2*m+1
    @cache
    def poly(j,u):
        return sum((a+1)*count*falling(j+1,b)*falling(j,b+a)*falling(u,m-1-a-2*b)
                   for a,b,count in terms)
    @cache
    def number(j,u):
        return ((j+2)*(u+2)*(u+1)*poly(j,u)**2
                -j*u*(u-1)*poly(j-1,u+2)*poly(j+1,u-2))
    for threshold in (m+2,2*m+3,4*m+3):
        j0=max(threshold,d+1)
        u0=threshold
        # Every pair (j,U) with j>d and U>=2 is in one of these four parts.
        if any(number(j,u)<0 for j in range(d+1,j0) for u in range(2,u0)):
            raise ValueError(dict(m=m,terms=terms,small_box=threshold))
        if any(min(forward([number(j,u0+i) for i in range(degree+1)]))<0
               for j in range(d+1,j0)):
            continue
        if any(min(forward([number(j0+i,u) for i in range(degree+1)]))<0
               for u in range(2,u0)):
            continue
        # Total degree <= 2*m+1. Take all mixed forward differences.
        rows=[forward([number(j0+j,u0+u) for u in range(degree+1-j)])
              for j in range(degree+1)]
        if all(min(forward([rows[j][u] for j in range(degree+1-u)]))>=0
               for u in range(degree+1)):
            return threshold
    raise ArithmeticError(dict(m=m,terms=terms,reason="difference certificate incomplete"))


def all_prefixes(limit,minimum=1):
    enc=Encoding(2*limit)
    states=[set(),{1}]
    for m in range(1,limit+1):
        if m>1:
            vals={enc.root(p) for p in states[-1]}
            for i in range(1,m//2+1):
                vals.update(enc.product(a,b) for a in states[i] for b in states[m-i])
            states.append(vals)
        if m<minimum:
            continue
        limits={}
        for state in states[m]:
            threshold=certify(m,decode(state,enc))
            limits[threshold]=limits.get(threshold,0)+1
        print(json.dumps(dict(prefix=m,profiles=len(states[m]),threshold_counts=limits)),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('max_prefix',type=int)
    parser.add_argument('--min-prefix',type=int,default=1)
    args=parser.parse_args()
    all_prefixes(args.max_prefix,args.min_prefix)
