"""Recompute archived laws by real-space convolution, including every quotient entropy."""
import gzip
import json
from functools import cache
from pathlib import Path
import numpy as np
from fp import Grp, H

group = cache(Grp)


def distance(p, q, shape):
    rev = q.reshape(shape)[np.ix_(*[(-np.arange(n))%n for n in shape])]
    diff = np.zeros(shape)
    axes = tuple(range(len(shape)))
    for index,mass in np.ndenumerate(p.reshape(shape)):
        if mass:
            diff += mass*np.roll(rev,index,axes)
    return H(diff)-0.5*(H(p)+H(q))


def verify(r):
    shape = tuple(r["shape"])
    G = group(shape)
    a,b,x,y = [np.array(r[k]) for k in ("nu1","nu2","x1","x2")]
    for prob in (a,b,x,y):
        assert len(prob)==G.N and prob.min()>=-1e-13 and abs(prob.sum()-1)<1e-9
    k = distance(x,y,shape)
    D = distance(a,x,shape)+distance(b,y,shape)
    A = min(H(np.bincount(lab,weights=a))+H(np.bincount(lab,weights=b))+np.log(order)
            for lab,order in zip(G.labels,G.orders))-0.5*(H(a)+H(b))
    for value,key in [(k,"k"),(D,"D"),(A,"A")]:
        assert abs(value-r[key]) < 2e-9, (r["id"],key,value,r[key])


if __name__=="__main__":
    rows=json.load(gzip.open(Path(__file__).with_name("search-results.json.gz")))
    ratios=laws=0
    for r in rows:
        if r.get("eta_thr") is not None and all(k in r for k in ("k","D","A")):
            assert r["A"]>r["D"] and abs(r["k"]-r["eta_thr"]*(r["A"]-r["D"]))<1e-8,r["id"]
            ratios+=1
        if "nu1" in r:
            verify(r)
            laws+=1
    print(len(rows),"rows;",ratios,"ratios;",laws,"complete laws.")
