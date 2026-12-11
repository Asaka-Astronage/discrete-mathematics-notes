"""Independent integer checks for the quotient bound, slicing transfer and small boards."""
from itertools import product
from collections import Counter
from math import gcd
from pathlib import Path
import json


def threshold(p,d,r):
    return next(h for h in range(p**(d-1)+1)
                if p*h*h+(p-2*r)*h >= p**(d-1)*r*(p-r))


def shadows():
    for p in (5,7):
        d=3
        N=p**d
        dirs=[v for v in product((-1,0,1),repeat=d) if any(v)]
        assert all(any(sum(i*j for i,j in zip(x,v))%p==0 for v in dirs)
                   for x in product(range(p),repeat=d))
        for r in range(p):
            h=threshold(p,d,r)
            for j in range(h+2):
                s=(r*p**(d-1)-j)%N
                assert ((N-1)*j*j>=s*(N-s)) == (j>=h)
            print('p,r,energy minimum',p,r,h)
    for n,p in ((5,5),(7,7),(10,5),(15,5),(25,5),(35,5),(35,7),(49,7),(55,5),(77,7)):
        r=(n//p)**2%p
        print('board,prime,shadow threshold',n,p,threshold(p,3,r))
    # Pointwise Parseval by cyclotomic coefficient histograms of |Fhat|^2 at p=5,7.
    # Zero frequency separated; averaging over unit multiples groups the primitive roots.
    for p in (5,7):
        pts=[(t,2*t%p,0) for t in range(p)]
        N=p**3
        energy=0
        for xi in product(range(p),repeat=3):
            counts=Counter(sum(a*b for a,b in zip(xi,x))%p for x in pts)
            equal=sum(k*k for k in counts.values())
            energy+=p*equal-len(pts)**2
        assert energy==(p-1)*N*len(pts)


def moves(d):
    return [v for v in product((-1,0,1),repeat=d) if any(v) and next(i for i in v if i)==1]


def label(x,v,n):
    k=v.index(1)
    return tuple((x[j]-v[j]*x[k])%n for j in range(len(v)) if j!=k)


def transfer(d,n):
    # Count the small missing sets of actual punctures without materializing n^d cells.
    h=d-1
    a=list(range(d))
    holes=[]
    for t in range(h):
        x=[(t*(k+1)+k*k)%n for k in a[1:]]
        holes.append(((-sum((2**i)*z for i,z in enumerate(x,1)))%n,*x))
    for v in moves(d):
        assert sum((2**i)*z for i,z in enumerate(v))%n!=0
        lab=[label(x,v,n) for x in holes]
        assert len(set(lab))==h
        for i in range(d-1):
            # Alternatives agreeing on all facets would make a nonzero trade.
            assert sum(Counter(x[:i]+x[i+1:] for x in lab).values())==h
    # Direct missing-label reconstruction from S for a complete d=4 test.
    if d==4:
        latin=[((-sum((2**i)*z for i,z in enumerate(x,1)))%n,*x)
               for x in product(range(n),repeat=d-1)]
        for H in (set(holes),set([x for x in latin if x[1]==0][:h])):
            S=[x for x in latin if x not in H]
            grid=set(product(range(n),repeat=d-1))
            for v in moves(d):
                assert grid-{label(x,v,n) for x in S}=={label(x,v,n) for x in H}
    parity=list(product(range(2),repeat=d-1))
    even=[x for x in parity if sum(x)%2==0]
    odd=list(set(parity)-set(even))
    for i in range(d-1):
        assert Counter(x[:i]+x[i+1:] for x in even)==Counter(x[:i]+x[i+1:] for x in odd)
    assert h<len(even)==2**(d-2)
    print('dimension,order,h,trade threshold',d,n,h,len(even))


def cube5():
    p=5
    pts=list(product(range(p),repeat=3))
    def safe(x,y):
        diff={(a-b)%p for a,b in zip(x,y)}-{0}
        return len({min(t,p-t) for t in diff})>1
    adj=[sum(1<<j for j,y in enumerate(pts) if j>i and safe(x,y))
         for i,x in enumerate(pts)]
    # Enumerate all independent sets containing the origin; translation covers all maxima.
    counts=Counter()
    def walk(mask,size):
        counts[size]+=1
        while mask:
            bit=mask&-mask
            mask-=bit
            walk(mask&adj[bit.bit_length()-1],size+1)
    walk(adj[0],1)
    assert max(counts)==7
    print('cube5 maximum',max(counts),'origin-rooted counts',sorted(counts.items()))
    print('n=10 subgroup bound',2**3*max(counts))


if __name__=='__main__':
    for n,d in ((9,3),(10,3),(8,4),(15,4)):
        coefs=[6]+[10]*(d-2)
        counts=Counter(sum(a*b for a,b in zip(coefs,x))%n
                       for x in product(range(n),repeat=d-1))
        assert max(counts.values())<=gcd(coefs[0],n)*n**(d-2)
    print('hyperplane residue multiplicity estimates passed')
    shadows()
    for d,n in ((4,17),(5,37),(6,67)):
        transfer(d,n)
    cube5()
    layers = json.loads(Path('../../inputs/layers25.json').read_text())
    points = [(x,y,(2*y+b)%25) for x,b in layers for y in range(25)]
    assert len(points)==525
    for v in moves(3):
        assert len({label(x,v,25) for x in points})==525
    print('Wave 1 lower certificate: 525 different labels in every order-25 direction')
