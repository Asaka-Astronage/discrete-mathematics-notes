"""Local exchanges of whole layers on the order-25 torus."""
import argparse
from pathlib import Path
import json
import numpy as np

def search(steps):
    n=25
    x,z=np.divmod(np.arange(n*n),n)
    dx=x[:,None]-x
    dz=z[:,None]-z
    blocked=(dx==0)
    for s in range(-3,4):
        blocked |= (dz-s*dx)%n==0
    seed=[25*t+(7*t+16*(t//5))%25 for t in (0,2,4,6,8,10,11,12,13,14,16,18,20,22,24)]
    rng=np.random.default_rng(7030)
    best=seed[:]
    active=np.zeros(n*n,dtype=bool)
    active[seed]=True
    for step in range(steps):
        if step%350==0:
            active[:]=False
            active[best]=True
            active[rng.choice(best,4,replace=False)]=False
            counts=blocked[active].sum(axis=0)
        free=np.flatnonzero((counts==0)&~active)
        if free.size:
            v=rng.choice(free)
        else:
            candidates=np.flatnonzero((counts==1)&~active)
            if not candidates.size or rng.random()<0.05:
                candidates=np.flatnonzero((counts==2)&~active)
            if not candidates.size:
                continue
            v=rng.choice(candidates)
            for u in np.flatnonzero(active & blocked[v]):
                active[u]=False
                counts-=blocked[u]
        active[v]=True
        counts+=blocked[v]
        if active.sum()>len(best):
            best=np.flatnonzero(active).tolist()
    return [divmod(i,n) for i in best]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--steps",type=int,default=100000)
    p.add_argument("--save",type=Path)
    args=p.parse_args()
    rows=search(args.steps)
    print(len(rows),rows,flush=True)
    if args.save:
        args.save.write_text(json.dumps(rows)+"\n")
