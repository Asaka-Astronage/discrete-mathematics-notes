"""Walk between locally optimal 525-point placements using exact integer neighborhood repairs."""
from pathlib import Path
from itertools import product
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import json,sys
def run(period,trials,random_seed):
    rng=np.random.default_rng(random_seed);n=25
    pts=np.array(list(product(range(n),range(period),range(n))),dtype=int)
    D=[v for v in product((-1,0,1),repeat=3) if next((a for a in v if a),0)==1]
    keys=[]
    for f,v in enumerate(D):
        k=v.index(1)
        for t in range(0,25,period):
            q=(pts+np.array((0,t,2*t)))%n
            a,b=[(q[:,j]-s*q[:,k])%n for j,s in enumerate(v) if j!=k]
            keys.append(f*625+25*a+b)
    keys=np.array(keys).T
    files=[p for p in Path('witnesses').glob('packing_25*.json') if len(json.loads(p.read_text()))==525]
    # Only seeds invariant under this particular order-five subgroup may be compressed.
    seeds=[]
    for p in files:
        atoms={tuple(q) for q in json.loads(p.read_text())}
        if all((x,(y+period)%25,(z+2*period)%25) in atoms for x,y,z in atoms):
            seeds.append({i for i,q in enumerate(pts.tolist()) if tuple(q) in atoms})
    for i in range(trials):
        if i%100==0:
            cur=set(seeds[(i//100)%len(seeds)])
        old=np.array(sorted(cur))
        own=np.full(8125,-1)
        own[keys[old]]=old[:,None]
        blocked=own[keys]
        # Orbits repeat occupied owners; count those once.
        blocks=[set(row)-{-1} for row in blocked.tolist()]
        cost=np.array([len(b) if j not in cur else 99 for j,b in enumerate(blocks)])
        small=np.flatnonzero(cost<=min(8,cost.min()+3))
        q=int(rng.choice(np.flatnonzero(cost<=cost.min()+1)))
        release=set(blocks[q])
        for k in range(int(rng.integers(8,30))):
            pool=rng.choice(small,min(len(small),150),replace=False)
            def marginal(v):
                a=len(blocks[v]-release)
                return a-.5*len(blocks[v]&release) if a else 100
            release.update(blocks[min(pool,key=marginal)])
        candidates=[j for j,b in enumerate(blocks) if (j not in cur or j in release) and b<=release]
        rows=keys[candidates].ravel()
        cols=np.repeat(np.arange(len(candidates)),keys.shape[1])
        A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(8125,len(candidates))).tocsc()
        weight=1+(rng.random(len(candidates))+[1 if j not in cur else 0 for j in candidates])/(3*len(candidates))
        res=milp(-weight,integrality=np.ones(len(weight)),bounds=Bounds(0,1),constraints=LinearConstraint(A,0,1),options={'time_limit':1})
        if res.x is None:continue
        take={j for j,z in zip(candidates,res.x) if z>.5}
        if len(take)>=len(release):
            cur=(cur-release)|take
        if len(cur)*25//period>525:
            found=[(int(x),int((y+t)%25),int((z+2*t)%25)) for j in cur for x,y,z in [pts[j]] for t in range(0,25,period)]
            Path(f'witnesses/neutral25_{period}.json').write_text(json.dumps(found)+'\n')
            print('improved',i,len(found),flush=True);return
        if i%20==0:print('iteration',i,'freed',len(release),'replaced',len(take-release),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
