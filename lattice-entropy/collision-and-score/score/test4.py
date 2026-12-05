import numpy as np, json, sys

from score_lib import *
rows=[]
# Jensen-gap identity at a full-support fixed point with k>0 (Z/64, eta=1/9, reference = start)
N=64; g=cyc(N); x=np.arange(N); eta=1/9
for sig in (3.0,4.0):
    dd=np.minimum(x,N-x); m0=np.exp(-dd**2/(2*sig**2)); m0/=m0.sum()
    r=run(g,m0.copy(),m0.copy(),eta,iters=20000,tol=1e-15); m1,m2=r['m1'],r['m2']
    p12=g.diff(m1,m2); p10=g.diff(m1,m0)
    for a in (1,2,5):
        u=-np.log(np.roll(m1,-a))+np.log(m1)          # u(x)=L1(x+a)-L1(x)
        Eu=float((m1*u).sum())
        def EJ(p,b):
            v=-np.log(np.roll(p,-a))+np.log(p)       # v(s)=L(s+a)-L(s)
            Tu=np.zeros(N);
            for xx in range(N):
                for yy in range(N): Tu[g.sub[xx,yy]]+=m1[xx]*b[yy]*u[xx]
            return float(Tu.sum()-(p*v).sum())      # E[E[u|S]] - E v
        lhs=EJ(p12,m2)+eta*EJ(p10,m0); rhs=0.5*(1+eta)*Eu
        rows.append(dict(id=f"jensen_identity:Z/64_gauss_sig={sig},a={a},eta=0.111",k=r['k'],its=r['its'],lhs_EJ12_plus_eta_EJ10=lhs,rhs_half_1pluseta_Eu=rhs,abs_err=abs(lhs-rhs),KL_shift=Eu)); print(rows[-1])
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
