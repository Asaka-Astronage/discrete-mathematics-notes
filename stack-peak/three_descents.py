"""Target the remaining U <= 9 inequalities when the fiber has three descents."""
from fractions import Fraction
from math import comb, lcm, prod
import argparse
import json
import random

from laminar_search import polynomial


def leaves_for_upper_degrees(a, extra, band):
    # M_{a+s} divided by C_{floor(a/2)}. The denominator clearing factor
    # is shared across all s and all u, hence is harmless in a sum of products.
    start=a//2
    catalan_ratios=[Fraction(1)]
    for b in range(start+1,(a+extra)//2+1):
        catalan_ratios.append(catalan_ratios[-1]*Fraction(2*(2*b-1),b+1))
    rows=[]
    denominator=1
    for s in range(extra+1):
        m=a+s; b=m//2; u=m%2
        c=catalan_ratios[b-start]*(m if u else 1)
        row=[Fraction(0)]*(band+1)
        while u<=band and b>=0:
            row[u]=c
            denominator=lcm(denominator,c.denominator)
            c*=Fraction(b*(b+1),(u+1)*(u+2))
            b-=1
            u+=2
        rows.append(row)
    return [[int(x*denominator) for x in row] for row in rows]


def high(template, shifts, weights, band=11):
    x,y,z=weights
    extra=x+y+z
    leaves=[leaves_for_upper_degrees(a,extra,band) for a in shifts]
    bound=comb(extra+3,3)*prod(max(map(sum,leaf)) for leaf in leaves)
    width=bound.bit_length()
    mask=(1<<(width*(band+1)))-1
    A,B,C,D=[[sum(c<<(u*width) for u,c in enumerate(row)) for row in leaf]
             for leaf in leaves]
    def unit_sum(a,b,s):
        return sum(a[i]*b[s-i] for i in range(s+1)) & mask
    if template=='balanced':
        left=[unit_sum(A,B,x+i) for i in range(z+1)]
        right=[unit_sum(C,D,y+i) for i in range(z+1)]
    else:
        pair=[unit_sum(A,B,x+i) for i in range(y+z+1)]
        left=[unit_sum(pair,C,y+i) for i in range(z+1)]
        right=D
    value=unit_sum(left,right,z)
    return [(value>>(u*width))&((1<<width)-1) for u in range(band+1)]


def run(trials, seed):
    rng=random.Random(seed)
    best=None;triples=0;largest=0
    for i in range(trials):
        template=rng.choice(('balanced','comb'))
        shifts=[rng.choice((0,1,2,3,5,15,63,127,512,10**6,10**12,10**24))
                + rng.randrange(2) for _ in range(4)]
        weights=[rng.randrange(5) for _ in range(3)]
        if i%4 and best is not None:
            _,template,shifts,weights,_=best
            shifts=shifts.copy();weights=weights.copy()
            if rng.randrange(2):
                shifts[rng.randrange(4)]=rng.choice((0,1,2,9,256,10**5,10**15))+rng.randrange(2)
            else:
                weights[rng.randrange(3)]=rng.randrange(12)
        if i<6:
            shifts=[rng.randrange(9) for _ in range(4)]
        e=sum(shifts)+sum(weights);n=e+7;largest=max(largest,n)
        co=high(template,shifts,weights)
        if i<6:
            x,y,z=weights;a,b,c,d=shifts
            if template=='balanced':
                parents=[-1,0,1,1,0,4,4]
                ws=[z,x,a,b,y,c,d]
                atoms=[0,0,1,1,0,1,1]
            else:
                parents=[-1,0,1,2,2,1,0]
                ws=[z,y,x,a,b,c,d]
                atoms=[0,0,0,1,1,1,1]
            full=polynomial(parents,ws,atoms)
            ref=[full[(e-u)//2] if e>=u and e%2==u%2 and
                 (e-u)//2<len(full) else 0 for u in range(12)]
            first=next(j for j,v in enumerate(ref) if v)
            assert all(c*ref[first]==v*co[first] for c,v in zip(co,ref))
        for u in range(2+e%2,10,2):
            if e-u<2:
                continue
            lo,mid,hi=co[u+2],co[u],co[u-2]
            if mid*mid<lo*hi:
                print(json.dumps(dict(template=template,shifts=shifts,weights=weights,u=u)),flush=True)
                raise ValueError('high-degree inequality violation')
            if lo*hi:
                triples+=1
                ratio=Fraction(mid*mid,lo*hi)
                if best is None or ratio<best[0]:
                    best=ratio,template,shifts,weights,u
    ratio,template,shifts,weights,u=best
    return dict(trials=trials,seed=seed,max_n=largest,positive_triples=triples,
                min_ratio=str(ratio),template=template,shifts=shifts,weights=weights,u=u)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--trials',type=int,default=5000)
    cli.add_argument('--seed',type=int,default=446123)
    args=cli.parse_args()
    print(json.dumps(run(args.trials,args.seed)))
