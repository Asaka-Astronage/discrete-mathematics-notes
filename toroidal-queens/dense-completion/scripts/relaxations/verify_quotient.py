"""Exact character checks by collecting fifth-cyclotomic cosets in order 25."""
from pathlib import Path
import itertools as it,json,numpy as np
from fractions import Fraction
from math import lcm
P=list(it.product(range(25),repeat=3))
for t in [(0,1,2),(1,1,2)]:
    k={(0,0,0):Fraction(1)}
    for points,value in json.loads(Path('logs/quotient_'+''.join(map(str,t))+'.json').read_text()):
        for q in points:
            assert tuple(q) not in k and Fraction(value)>=0
            k[tuple(q)]=Fraction(value)
    physical={}
    for q,value in k.items():
        for j in range(5):
            r=tuple((a+5*j*b)%25 for a,b in zip(q,t))
            assert r not in physical
            if any(q):assert len({min(i,25-i) for i in r if i})>1
            physical[r]=value
    assert sum(k.values())==125
    scale=lcm(*(q.denominator for q in k.values()))
    # Each frequency on the quotient is represented by one annihilating 5t.
    q=np.array(list(k));weights=np.array([int(s*scale) for s in k.values()],dtype=np.int64)
    assert 125*scale<2**62
    seen=0
    for f in P:
        if sum(a*b for a,b in zip(f,t))%5:continue
        hist=np.zeros(25,dtype=np.int64);np.add.at(hist,q@f%25,weights)
        # Reduce sum hist[j] X^j modulo 1+X^5+...+X^20.
        reduced=(hist[:20].reshape(4,5)-hist[20:]).ravel()
        assert not np.any(reduced[1:]) and reduced[0]>=0
        seen+=1
    print(t,seen,'exact nonnegative Fourier coefficients; objective',sum(k.values()))
