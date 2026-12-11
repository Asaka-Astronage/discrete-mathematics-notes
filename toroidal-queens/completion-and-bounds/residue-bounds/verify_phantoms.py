"""Read exported weights on the single cyclic board and sum each physical line."""
from itertools import product
from pathlib import Path
import numpy as np


def labels(coords,v,n):
    k = next(i for i,s in enumerate(v) if s)
    i,j = [t for t in range(3) if t!=k]
    return ((coords[i]-v[i]*v[k]*coords[k])%n)*n+(coords[j]-v[j]*v[k]*coords[k])%n


def verify(path):
    with np.load(path) as data:
        a,seed,centers = (data[k] for k in ('weights','seed','centers'))
        p,m = int(data['p']),int(data['m'])
    n = p*m
    r = m*m%p
    h = r*(p*p-len(seed))
    assert len(centers)==r and a.dtype==np.int64 and a.shape==(n,)*3
    assert n**3*int(abs(a).max()) < 2**63
    assert int(a.sum())==n*n-h and a.min()<0
    coord = np.indices((n,)*3).reshape(3,-1)
    label_grid = np.indices((n,n))
    shadow = np.zeros(p**3,dtype=np.int64)
    np.add.at(shadow,np.ravel_multi_index(coord%p,(p,)*3),a.ravel())
    expected_shadow = np.full((p,)*3,(m*m-r)//p,dtype=np.int64)
    for x in seed:
        expected_shadow[tuple(x)] += r
    assert np.array_equal(shadow,expected_shadow.ravel())
    for v in product((-1,0,1),repeat=3):
        if not any(v) or next(i for i in v if i)!=1:
            continue
        totals = np.zeros(n*n,dtype=np.int64)
        np.add.at(totals,labels(coord,v,n),a.ravel())
        small = labels(seed.T,v,p)
        coarse = labels(centers.T,v,m)
        assert len(set(small))==len(seed) and len(set(coarse))==r
        projected = lambda k: label_grid[0]%k*k + label_grid[1]%k
        holes = ~np.isin(projected(p),small) & np.isin(projected(m),coarse)
        assert np.array_equal(totals,1-holes.ravel()) and holes.sum()==h
    print(n,h,'holes in EACH of 13 families; all',13*n*n,'integer line sums verified;',
          'point extrema',a.min(),a.max(),'shadow extrema',shadow.min(),shadow.max())


if __name__=='__main__':
    for path in sorted(Path('logs').glob('signed_*.npz')):
        verify(path)
