"""Prove sufficient distance from the top degree for 4, 5 and 6 factors."""
from math import comb


def numerator(r,k,u):
    d=(u+2-r)*(u+3-r)
    v=u+r-2
    t=k-1+2*r
    return 4*t*v*d*(k+1)*(k+2)*(u+2)**2-k*u*(t*v*(u+2)+(k+2)*d)**2


def delta(values):
    row=[]
    while values:
        row.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return row


def verify(r,threshold):
    # First take forward differences in u. The polynomial has degree <= 5 in u.
    def in_u(k):
        return delta([numerator(r,k,u) for u in range(threshold,threshold+6)])
    # Use an orthant starting at k=32, and each smaller integer k individually.
    small=[c for k in range(1,32) for c in in_u(k)]
    block=[in_u(k) for k in range(32,36)]
    # Degree <=3 in k. The tensor product Newton expansion is exact.
    rest=[c for j in range(6) for c in delta([row[j] for row in block])]
    assert min(small+rest)>=0,(r,threshold,min(small),min(rest))
    return min(small),min(rest)


if __name__=='__main__':
    for r,u in [(4,10),(5,33),(6,204)]:
        print(r,u,verify(r,u))
