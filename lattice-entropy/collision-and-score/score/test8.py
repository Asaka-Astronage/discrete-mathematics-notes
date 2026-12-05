import numpy as np, json, sys

from score_lib import *
rows=[]
for n,p in ((1,0.1),(1,0.03),(1,0.3),(4,0.1),(4,0.03)):
    g=f2(n); ref=np.array([p**bin(x).count('1')*(1-p)**(n-bin(x).count('1')) for x in range(g.N)])
    res=[]
    for eta in (0.5,1.0,1.25,1.5,1.75,2.0,2.5,3.0):
        r=run(g,ref.copy(),ref.copy(),eta,iters=200000,tol=1e-14)
        res.append((eta,r['k'],r['its']))
        rows.append(dict(id=f"F2^{n}_ref=Bern({p})^n_threshold:eta={eta:.3f}",k=r['k'],H1=r['H1'],tau=r['tau'],its=r['its'],tau_pointmass_pair=float(eta*H(ref)),k0=r['k0']))
    print(n,p,[(e,float('%.3g'%k),i) for e,k,i in res]); sys.stdout.flush()
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
