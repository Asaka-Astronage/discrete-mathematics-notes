import numpy as np, json, sys

from score_lib import *
rng=np.random.default_rng(99); rows=[]
def h(p): p=np.clip(p,1e-300,1); q=np.clip(1-p,1e-300,1); return -(p*np.log(p)+q*np.log(q))
def cv(a,b): return a*(1-b)+b*(1-a)
# (a) F2 の格子の総当たり、非対称な参照 (r1,r2)
g=np.unique(np.concatenate([np.logspace(-12,-1,300),np.linspace(0.1,0.9,500),1-np.logspace(-12,-1,300),[0.0,1.0]]))
P1,P2=np.meshgrid(g,g,indexing='ij')
for eta in (0.7,0.9,0.99,1.01,1.1,1.3):
    worst=0; cnt=0; ex=None
    for r1 in (0.01,0.05,0.1,0.2,0.3,0.4,0.5):
        for r2 in (0.01,0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.8,0.95):
            T=h(cv(P1,P2))-0.5*h(P1)-0.5*h(P2)+eta*(h(cv(P1,r1))-0.5*h(P1)-0.5*h(r1))+eta*(h(cv(P2,r2))-0.5*h(P2)-0.5*h(r2))
            i=np.unravel_index(np.argmin(T),T.shape); k=float(h(cv(P1[i],P2[i]))-0.5*h(P1[i])-0.5*h(P2[i])); cnt+=1
            if k>worst: worst=k; ex=(r1,r2,float(P1[i]),float(P2[i]))
    rows.append(dict(id=f"grid_F2_allrefs:eta={eta:.2f},refs={cnt}",max_k_at_global_min=worst,example=ex)); print(rows[-1]); sys.stdout.flush()
# (b) F2^2, F2^3: 乱数の完全台の参照（非 iid）、流れの極限
for n in (2,3):
    G_=f2(n)
    for eta in (0.5,0.9,0.99,1.1,1.5):
        ks=[]
        for tr in range(12):
            n1=rng.dirichlet(np.ones(G_.N)*0.5)+1e-9; n1/=n1.sum(); n2=rng.dirichlet(np.ones(G_.N)*0.5)+1e-9; n2/=n2.sum()
            a,b=n1.copy(),n2.copy()
            for it in range(100000):
                a2,b2=step(G_,a,b,n1,n2,eta); ch=np.abs(a2-a).sum()+np.abs(b2-b).sum(); a,b=a2,b2
                if ch<1e-14: break
            ks.append(G_.d(a,b))
        rows.append(dict(id=f"F2^{n}_randrefs_flow:eta={eta:.2f},runs=12",max_k=float(max(ks)),n_k_pos=int(sum(k>1e-9 for k in ks)))); print(rows[-1]); sys.stdout.flush()
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
