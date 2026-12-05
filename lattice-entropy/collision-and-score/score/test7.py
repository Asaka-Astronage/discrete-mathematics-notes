import numpy as np, json, sys

from score_lib import *
rng=np.random.default_rng(21); rows=[]
def out(d): rows.append(d); print(d); sys.stdout.flush()
for n in (4,6):
    g=f2(n)
    for p in (0.1,0.03):
        ref=np.array([p**bin(x).count('1')*(1-p)**(n-bin(x).count('1')) for x in range(g.N)])
        for eta in (1/9,0.3,1.0,3.0,10.0):
            r=run(g,ref.copy(),ref.copy(),eta,iters=20000)
            # also from a random full-support start with the same reference: do by hand
            a=rnd(rng, g.N); b=rnd(rng, g.N); t_prev=None; inc=0
            for it in range(20000):
                a2,b2=step(g,a,b,ref,ref,eta); ch=np.abs(a2-a).sum()+np.abs(b2-b).sum(); a,b=a2,b2
                if ch<1e-13: break
            out(dict(id=f"F2^{n}_ref=Bern({p})^n:eta={eta:.3f}",k0=r['k0'],k_from_ref=r['k'],tau_from_ref=r['tau'],H1=r['H1'],its=r['its'],maxinc=r['maxinc_undamped'],
                     minmass=float(r['m1'].min()),k_from_random=g.d(a,b),tau_from_random=tau(g,a,b,ref,ref,eta),tau_uniform_pair=float(2*eta*g.d(ref,np.ones(g.N)/g.N)),tau_pointmass_pair=float(2*eta*0.5*H(ref))))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
