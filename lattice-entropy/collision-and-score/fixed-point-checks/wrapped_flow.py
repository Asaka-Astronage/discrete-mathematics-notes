"""Narrow cyclic Gaussian score flows and the point-mass necessary condition."""
from finite_laws import *
for m in [3,4,5,6,8,16,64]:
    for sig in [0.5,0.8,1.2,2.0,3.0]:
        if sig>m/4: continue
        x=np.arange(m); dd=np.minimum(x,m-x); g=np.exp(-dd**2/(2*sig**2)); g/=g.sum()
        sub=cyc_sub(m); mu=flow_iid(sub,g,g,1/9,steps=6000)
        k=dist(sub,mu,mu); H0=H(g)
        e2 = k <= (1/9)*H(mu)
        print(f"Z/{m}, σ={sig}: k={k:.6f}, H(最終反復)={H(mu):.4f}, E2(k≤ηH)={e2}, 最小質量 {mu.min():.2e}")
