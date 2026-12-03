"""All four-coordinate laminar sum parameters of bounded total weight.
The other inequalities for three descents are covered by PARTIAL_PROOF.md.
"""
import argparse
from fractions import Fraction
from math import comb
import json


def exhaustive(min_e, limit):
    width=(comb(limit+3,3)*3**limit).bit_length()
    digit=(1<<width)-1
    mask=(1<<(6*width))-1
    leaf=[]
    for m in range(limit+1):
        leaf.append(sum((comb(m,u)*comb(m-u,(m-u)//2)//((m-u)//2+1))<<(width*u)
                        for u in range(m%2,min(m,5)+1,2)))
    pairs=[(a,b) for a in range(limit//2+1) for b in range(a,limit-a+1)]
    pair={}
    for a,b in pairs:
        pair[a,b]=[sum(leaf[a+i]*leaf[b+s-i] for i in range(s+1)) & mask
                   for s in range(limit-a-b+1)]
    counts=[[0,0] for _ in range(limit+1)]
    best=[None]*(limit+1)

    def check(value,e,shape,args):
        counts[e][shape]+=1
        if e%2:
            value >>= width
        high=value & digit
        mid=(value>>(2*width)) & digit
        low=(value>>(4*width)) & digit
        if not high or not low:
            return
        u=mid*mid;v=low*high
        if u<v:
            raise ValueError(dict(e=e,shape=shape,parameters=args,low=low,mid=mid,high=high))
        prev=best[e]
        if prev is None or u*prev[1]<v*prev[0]:
            best[e]=(u,v,shape,args)

    # Balanced shape. Fix the entire internal weight s=x+y+z. Configurations
    # of the two pairs have totals t and s-t, with x <= t <= s-y.
    for a,b in pairs:
        f=pair[a,b]
        for c,d in pairs:
            base=a+b+c+d
            if base>limit or (a,b)>(c,d):
                continue
            g=pair[c,d]
            for s in range(max(0,min_e-base),limit-base+1):
                e=base+s
                prefix=[0]
                for t in range(s+1):
                    prefix.append(prefix[-1]+((f[t]*g[s-t]) & mask))
                for x in range(s+1):
                    start=prefix[x]
                    for y in range(x if (a,b)==(c,d) else 0,s-x+1):
                        check(prefix[s-y+1]-start,e,0,(a,b,c,d,x,y,s-x-y))

    # Comb shape. If triple multiplicity y is zero, the balanced shape with
    # only one nontrivial pair support already covers that family.
    for a,b in pairs:
        f=pair[a,b]
        for c in range(limit-a-b+1):
            room=limit-a-b-c
            triple=[[] for _ in range(room+1)]
            for t in range(room+1):
                acc=0
                for x in range(t,-1,-1):
                    acc+=((f[x]*leaf[c+t-x]) & mask)
                    triple[x].append(acc)
            for d in range(room+1):
                base=a+b+c+d
                for s in range(max(1,min_e-base),limit-base+1):
                    e=base+s
                    for x in range(s):
                        if x==0 and b>c:
                            continue
                        g=triple[x]
                        acc=0
                        for y in range(s-x,0,-1):
                            acc+=((g[y]*leaf[d+s-x-y]) & mask)
                            check(acc,e,1,(a,b,c,d,x,y,s-x-y))
    for e in range(min_e,limit+1):
        record=dict(e=e,n=e+7,balanced=counts[e][0],comb=counts[e][1])
        if best[e]:
            up,down,shape,args=best[e]
            record.update(min_last_ratio=str(Fraction(up,down)),shape=['balanced','comb'][shape],
                          shifts=args[:4],weights=args[4:])
        print(json.dumps(record),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('min_e',type=int)
    parser.add_argument('max_e',type=int)
    opts=parser.parse_args()
    exhaustive(opts.min_e,opts.max_e)
