"""Order-25 full-length layers as a finite multi-column packing problem."""
from itertools import combinations,product
from collections import defaultdict
from pathlib import Path
import subprocess, json,sys

def solve(seedfile,destroy,trial):
    import random
    rng=random.Random(trial)
    cells=list(product(range(25),repeat=2))
    seed=[(x,b) for x,b in cells if [x,0,b] in json.loads(Path(seedfile).read_text())]
    fixed=rng.sample(seed, max(0,len(seed)-destroy))
    def keys(x,b):
        return (x,*( (b-s*x)%25 for s in range(-3,4)))
    def ok(p,q):
        return all(a!=b for a,b in zip(keys(*p),keys(*q)))
    cells=[p for p in cells if p not in fixed and all(ok(p,q) for q in fixed)]
    # Use exact MILP integer solutions only as candidate witnesses.
    import numpy as np
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import csc_matrix
    incidence=np.zeros((200,len(cells)))
    for i,p in enumerate(cells):
        for k,v in enumerate(keys(*p)): incidence[25*k+v,i]=1
    res=milp(-np.ones(len(cells)),integrality=np.ones(len(cells)),bounds=Bounds(0,1),constraints=LinearConstraint(csc_matrix(incidence),0,1),options={'time_limit':2.0})
    found=fixed+[p for i,p in enumerate(cells) if res.x is not None and res.x[i]>.5]
    if len(found)>21:
        Path('witnesses/layer_improved.json').write_text(json.dumps([(x,y,(2*y+b)%25) for x,b in found for y in range(25)])+'\n')
    print(trial,destroy,len(cells),len(found),flush=True)
    return len(found)>21
if __name__=='__main__':
    import os
    for i in range(100):
        if solve('witnesses/packing_25_0_1_2.json',5+i%8,i):break
