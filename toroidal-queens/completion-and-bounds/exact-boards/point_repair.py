"""Integer set packing after freeing points in selected full layers of an order-25 witness."""
from itertools import product
from collections import Counter
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
def run(period,seconds,trials):
    n=25
    pts=list(product(range(n),range(period),range(n))) # orbit representatives y < period
    def orbit(p):
        x,y,z=p
        return [(x,(y+t)%n,(z+2*t)%n) for t in range(0,n,period)]
    directions=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]
    def line_keys(p):
        keys=set()
        for i,v in enumerate(directions):
            k=next(j for j,c in enumerate(v) if c)
            for q in orbit(p):
                a,b=[(x-c*q[k])%n for j,(x,c) in enumerate(zip(q,v)) if j!=k]
                keys.add((i*n+a)*n+b)
        return keys
    keys=[line_keys(p) for p in pts]
    rng=np.random.default_rng(7400+period)
    for trial in range(trials):
        filename=['packing_25_0_1_2.json','packing_25_1_2_3.json'][0]
        seed=set(map(tuple,json.loads(Path('witnesses',filename).read_text())))
        chosen=[i for i,p in enumerate(pts) if p in seed]
        old=set(chosen)
        owner={key:i for i in chosen for key in keys[i]}
        blockers=[{owner[key] for key in ks if key in owner} for ks in keys]
        if trial==0: print('period',period,'blocking histogram',sorted(Counter(len(b) for i,b in enumerate(blockers) if i not in old).items()),flush=True)
        nonseed=[i for i,b in enumerate(blockers) if i not in old and len(b)<=min(7,period+2)]
        anchor=int(rng.choice(nonseed))
        if trial%3==0:
            xy={pts[j][0] for j in blockers[anchor]}
            xy.update(rng.choice(list({pts[j][0] for j in chosen}),size=7,replace=False))
            release={j for j in chosen if pts[j][0] in xy}
        else:
            release=set(blockers[anchor])
            for _ in range(6+trial%13):
                pool=rng.choice(nonseed,min(100,len(nonseed)),replace=False)
                i=min(pool,key=lambda i:len(blockers[i]-release)-0.3*len(blockers[i]&release) if blockers[i]-release else 100)
                release.update(blockers[i])
        pool=[i for i,b in enumerate(blockers) if i in release or (i not in old and b<=release)]
        rows=[];cols=[]
        for j,i in enumerate(pool):
            for k in keys[i]:rows.append(k);cols.append(j)
        A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(13*n*n,len(pool))).tocsc()
        result=milp(-np.ones(len(pool)),integrality=np.ones(len(pool)),bounds=Bounds(0,1),constraints=LinearConstraint(A,0,1),options={'time_limit':seconds})
        gain=None
        if result.x is not None:
            new=[i for i,w in zip(pool,result.x) if w>.5]
            gain=len(new)-len(release)
            if gain>0:
                found=sorted(q for i in (old-release)|set(new) for q in orbit(pts[i]))
                Path(f'witnesses/repair25_{period}.json').write_text(json.dumps(found)+'\n')
                print("improvement",len(found),flush=True)
                return
        print(trial,'freed',len(release),'pool',len(pool),'gain',gain,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
