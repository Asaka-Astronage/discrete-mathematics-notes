"""Independent HLS checks by contingency tables, physical line shifts and adjoints."""
from itertools import product
from math import comb
from fractions import Fraction
from pathlib import Path
import json
import numpy as np


def kernel_by_tables(n,p):
    # With first bit fixed, the other two bits form a 2x2 table.
    L = n-p
    g = np.zeros((n,)*3,dtype=np.int64)
    def tables(k,b,c):
        return np.minimum(b,c)-np.maximum(0,b+c-k)+1
    for a in range(L+1):
        k = L-a
        b,c = np.ogrid[:k+1,:k+1]
        low = tables(k,b,c)
        for u in range(a+1 if p==7 else 1):
            for v in range(a+1):
                mult = min(u,v)-max(0,u+v-a)+1
                g[a,u:u+k+1,v:v+k+1] += mult*low
    assert int(g.sum())==comb(n,p)
    return g


def line_sum(a,v):
    k = v.index(1)
    u,w = [v[j] for j in range(3) if j!=k]
    levels = np.moveaxis(a,k,0)
    total = sum(np.roll(layer,(-j*u,-j*w),axis=(0,1))
                for j,layer in enumerate(levels))
    return np.moveaxis(np.array([np.roll(total,(j*u,j*w),axis=(0,1))
                                 for j in range(len(levels))]),0,k)


def reconstruct(n,dirs,occupied):
    # Adjoint telescoping; U is n^D times the visible part of the point array.
    U = np.zeros((n,)*3,dtype=object)
    scale = 1
    for v,used in reversed(list(zip(dirs,occupied))):
        U = scale*used.astype(object) + n*U-line_sum(U,v)
        scale *= n
    return U,scale


def verify(path):
    data=json.loads(path.read_text())
    n,p,dirs=data['n'],data['p'],data['directions']
    g=kernel_by_tables(n,p)
    difference=g.copy()
    for v in dirs:
        difference -= np.roll(difference,v,axis=(0,1,2))
    assert not np.any(difference)
    M=comb(n,p)
    assert Fraction(M,n).denominator==p
    assert comb(n-1,p-1)%p==1
    occupied=[]
    coord=np.indices((n,)*3)
    for v,lab in zip(dirs,data['labels']):
        k=v.index(1)
        i,j=[t for t in range(3) if t!=k]
        hole=((coord[i]-v[i]*coord[k])%n==lab[0]) & ((coord[j]-v[j]*coord[k])%n==lab[1])
        assert hole.sum()==n
        occupied.append(1-hole.astype(int))
    U,scale=reconstruct(n,dirs,occupied)
    neg=(-np.arange(n))%n
    rev=g[np.ix_(neg,neg,neg)]
    at_origin=Fraction(int((U*rev).sum()),scale)
    assert at_origin.denominator==1
    print(n,p,'mass',M,'full mean',Fraction(M,n),'single-hole-per-direction origin value',at_origin)
    # Independently check the translated partial formula on genuine nontrivial
    # placements. A line with slope (1,2,0) supplies safe points on odd rough boards.
    if n in (5,7,25,35,49):
        pts=[(i,2*i%n,0) for i in range(n)]
        f=np.zeros((n,)*3,dtype=np.int64)
        for x in pts: f[x]=1
        lines=[line_sum(f,v) for v in dirs]
        assert all(a.max()==1 for a in lines)
        U,scale=reconstruct(n,dirs,lines)
        for x in [(0,0,0),(1,0,1),(2,3,4),(n-1,1,n-2)]:
            direct=sum(int(g[tuple((a-b)%n for a,b in zip(x,s))]) for s in pts)
            assert int((U*np.roll(rev,x,axis=(0,1,2))).sum())==scale*direct



def det(rows):
    """Fraction-preserving Gaussian elimination evaluated over the rationals."""
    a=[[Fraction(v) for v in row] for row in rows]
    value=Fraction(1)
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            value=-value
        pivot=a[i][i]
        value*=pivot
        for j in range(i+1,len(a)):
            ratio=a[j][i]/pivot
            for k in range(i,len(a)):
                a[j][k]-=ratio*a[i][k]
    return value


def check_alternant():
    for n,p in ((5,5),(7,7),(11,5),(15,7),(25,5),(49,7)):
        z=[i-3 for i in range(p+1)]
        h=[1]+[0]*(n-p)
        for a in z:
            for k in range(1,len(h)):
                h[k]+=a*h[k-1]
        vand=det([[a**j for j in range(p+1)] for a in z])
        numer=det([[a**j for j in range(p)]+[a**n] for a in z])
        assert vand and numer==h[-1]*vand
    # Also check the distinct-root vanishing by coefficient reduction modulo X^n-1.
    # The product of geometric factors over the unused roots gives a polynomial of
    # degree n-p-1; its next coefficient in the reciprocal for the used roots is zero.
    for n,p in ((11,5),(15,7),(25,5),(49,7)):
        exponents=[(a*(n-1)+2)%n for a in range(p+1)]
        h=np.zeros((n-p+1,n),dtype=np.int64)
        h[0,0]=1
        for a in exponents:
            for k in range(1,n-p+1):
                h[k]+=np.roll(h[k-1],a)
        def poly_div(f,g):
            f=list(f)
            out=[0]*(len(f)-len(g)+1)
            for i in reversed(range(len(out))):
                out[i]=f[i+len(g)-1]
                for j,k in enumerate(g):
                    f[i+j]-=out[i]*k
            return out,f
        factors={}
        for m in range(1,n+1):
            if n%m==0:
                f=[-1]+[0]*(m-1)+[1]
                for j,g in factors.items():
                    if m%j==0:
                        f,rem=poly_div(f,g)
                        assert not any(rem)
                factors[m]=f
        _,rem=poly_div(h[-1].tolist(),factors[n])
        assert not any(rem)
    print('alternant identity and distinct-root tests passed in exact arithmetic')


if __name__=='__main__':
    check_alternant()
    for path in sorted(Path('logs').glob('scalar_*.json')):
        verify(path)
