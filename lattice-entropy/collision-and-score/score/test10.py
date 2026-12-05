import numpy as np, json, sys

from score_lib import *
rows=[]; h=0.5*np.log(2); N=1024; g=cyc(N); c=N//2
u=unif(N,[c+i for i in range(200)])
for eta in (0.02,0.3,0.9,1.5,3.0):
    r=run(g,u.copy(),u.copy(),eta,iters=4000)
    x=np.arange(N)-c; m=r['m1']; mu=(m*x).sum(); v=float((m*(x-mu)**2).sum())
    rows.append(dict(id=f"Z_unif[0,200)_eta_scan:eta={eta:.2f}",k=r['k'],k_over_halflog2=r['k']/h,H1=r['H1'],var1=v,var_ref=float((200**2-1)/12),tau=r['tau'],tau_pointmass_pair=float(eta*np.log(200)),E2_pass=bool(r['k']<=eta*r['H1']),its=r['its'],maxinc=r['maxinc_undamped'])); print(rows[-1]); sys.stdout.flush()
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
