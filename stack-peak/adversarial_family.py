"""Four coordinates spanning a pair of products that violates the arbitrary-mixture analogue."""
from math import comb
import json

from three_descents import high


def upper_counts(q):
    # The root simplex can move between the two extreme points
    # (12q-2,1,1,1) and (6q+1,2q,2q,2q).
    e=12*q+1
    amin=6*q+1
    cat=[1]
    for i in range(1,e//2+1):
        cat.append(cat[-1]*(4*i-2)//(i+1))
    totals=[0]*6
    for m in range(amin,e-2):
        rest=e-m
        single=[(u,comb(m,u)*cat[(m-u)//2]) for u in range(m%2,min(5,m)+1,2)]
        for v in range(rest%2,min(5,rest)+1,2):
            k=(rest-v)//2
            num=3*comb(rest,v)*cat[k]*(rest-k-1)*(rest-k-2)
            triple,rem=divmod(num,(k+2)*(k+3))
            assert not rem
            for u,c in single:
                if u+v<=5:
                    totals[u+v]+=c*triple
    if q<=3:
        reference=high('balanced',[amin,1,1,1],[0,0,6*q-3],band=5)
        assert all(a*reference[1]==b*totals[1] for a,b in zip(totals,reference))
    high_c,mid,low=totals[1],totals[3],totals[5]
    if mid*mid<low*high_c:
        raise ValueError(dict(q=q,shifts=[amin,1,1,1],root=6*q-3))
    return dict(q=q,n=e+7,unmatched=3,coefficient_bits=[x.bit_length() for x in (low,mid,high_c)],
                floor_million_times_ratio=10**6*mid*mid//(low*high_c))


if __name__=='__main__':
    for q in (2,3,4,8,16,32,64,128,256,512,1024,2048,4096):
        print(json.dumps(upper_counts(q)),flush=True)
