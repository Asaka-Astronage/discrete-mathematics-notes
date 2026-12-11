"""Construct signed incidence solutions in CRT coordinates and export on Z/nZ."""
from pathlib import Path
import numpy as np


def base(p):
    if p==5:
        return [(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)]
    return [(i,2*i%p,0) for i in range(p)]


def build(p,m):
    I = np.indices((m,)*3)
    g = ((I[0]+2*I[1]+4*I[2])%m==0).astype('int64')
    r = m*m%p
    centers = [tuple(map(int,x)) for x in np.argwhere(g)[:r]]
    for z in centers:
        g[z] = 0
    scaled = m**3*g
    total = int(g.sum())
    assert total%p==0
    # The leading three axes are the p-board; the trailing three are the m-board.
    num = np.full((p,)*3+(m,)*3,total//p,dtype='int64')
    u = np.indices((p,)*3)
    for k in range(3):
        following = scaled.sum(axis=k,keepdims=True)//m
        assert np.all(scaled.sum(axis=k,keepdims=True)%m==0)
        i,j = [t for t in range(3) if t!=k]
        transversal = (u[i]+2*u[j])%p==0
        num += transversal[...,None,None,None]*(scaled-following)
        scaled = np.broadcast_to(following,g.shape)
    c = pow(m**3,-1,p)
    f = c*num + ((1-c*m**3)//p)*g
    for z in centers:
        for a in base(p):
            f[(*a,*z)] += 1
    n = p*m
    i,j,k = np.ogrid[:n,:n,:n]
    weight = f[i%p,j%p,k%p,i%m,j%m,k%m]
    np.savez_compressed(Path('logs')/f'signed_{n}.npz',weights=weight,centers=centers,
                        seed=base(p),p=p,m=m)
    print(n,'h',n*n-int(weight.sum()),'range',int(weight.min()),int(weight.max()))


if __name__=='__main__':
    for p,m in ((5,11),(5,13),(7,11),(7,13)):
        build(p,m)
