"""One point of the HLS convolution integrality test, with independent missing labels."""
from itertools import product
from math import comb, gcd
from functools import reduce
from pathlib import Path
import json
import numpy as np


def kernel(n,p):
    vertices = list(product((0,1),repeat=3))[:p+1]
    layers = np.zeros((n-p+1,n,n,n),dtype=np.int64)
    layers[0,0,0,0]=1
    for y in vertices:
        for k in range(1,n-p+1):
            layers[k] += np.roll(layers[k-1],y,axis=(0,1,2))
    assert layers[-1].sum()==comb(n,p)
    return layers[-1]


def solve(n,p):
    g = kernel(n,p).astype(object)
    I = np.indices((n,)*3)
    dirs = [v for v in product((-1,0,1),repeat=3) if any(v) and next(s for s in v if s)==1]
    D = len(dirs)
    mod = n**D
    target = comb(n,p)*n**(D-1)
    rows = []
    for t,v in enumerate(dirs):
        k = v.index(1)
        i,j = [i for i in range(3) if i!=k]
        label = (I[i]-v[i]*I[k])%n*n + (I[j]-v[j]*I[k])%n
        sums = np.zeros(n*n,dtype=object)
        np.add.at(sums,label.ravel(),g.ravel())
        g = n*g-sums[label]
        weights = [int(x)*n**(D-1-t)%mod for x in sums]
        base = weights[0]
        rows.append({(weight-base)%mod:idx for idx,weight in enumerate(weights)})
        target -= base
    assert not np.any(g)
    scale = reduce(gcd,(z for row in rows for z in row),mod)
    assert target%scale==0
    mod //= scale
    target = target//scale%mod
    rows = [{z//scale:idx for z,idx in row.items()} for row in rows]
    assert mod<10**7
    mask = (1<<mod)-1
    layers = [1]
    for row in rows:
        s = layers[-1]
        bits = 0
        for step in row:
            bits |= ((s<<step)&mask) | (s>>(mod-step))
        layers.append(bits)
    assert (layers[-1]>>target)&1
    labels = []
    for row,bits in reversed(list(zip(rows,layers[:-1]))):
        step = next(z for z in row if bits>>((target-z)%mod)&1)
        idx = row[step]
        labels.append([-(idx//n)%n,-(idx%n)%n])
        target = (target-step)%mod
    assert target==0
    witness = dict(n=n,p=p,directions=dirs,labels=labels[::-1])
    Path(f'logs/scalar_{n}_{p}.json').write_text(json.dumps(witness)+'\n')
    print(n,p,'h=0 fails; h=1 passes at origin; reduced modulus',mod,flush=True)


if __name__=='__main__':
    for n,p in ((5,5),(7,7),(10,5),(15,5),(25,5),(35,5),(35,7),(49,7)):
        solve(n,p)
