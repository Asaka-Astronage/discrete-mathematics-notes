# 別コードの照合：F2 上で tau(p1,p2) を格子で総当たり（流れを使わない）
import numpy as np, json
def h(p): p=np.clip(p,1e-300,1); q=np.clip(1-p,1e-300,1); return -(p*np.log(p)+q*np.log(q))
def cv(a,b): return a*(1-b)+b*(1-a)
rows=[]
for r in (0.1,0.03):
    for eta in (1/9,0.5,1.0,1.5,2.0,3.0):
        # 対数格子（0 の近く）＋一様格子
        g=np.unique(np.concatenate([np.logspace(-12,-1,400),np.linspace(0.1,0.5,400),[0.0]]))
        P1,P2=np.meshgrid(g,g,indexing='ij')
        T=h(cv(P1,P2))-0.5*h(P1)-0.5*h(P2)+eta*(h(cv(P1,r))-0.5*h(P1)-0.5*h(r))+eta*(h(cv(P2,r))-0.5*h(P2)-0.5*h(r))
        i=np.unravel_index(np.argmin(T),T.shape); p1,p2=P1[i],P2[i]
        k=float(h(cv(p1,p2))-0.5*h(p1)-0.5*h(p2))
        tpt=float(eta*h(r)); tun=float(2*eta*0.5*(np.log(2)-h(r)))
        rows.append(dict(id=f"grid_F2_ref=Bern({r}):eta={eta:.3f}",argmin_p1=float(p1),argmin_p2=float(p2),tau_min=float(T[i]),k_at_min=k,tau_pointmass_pair=tpt,tau_uniform_pair=tun,min_below_k0_pairs=float(min(tpt,tun)-T[i])))
        print(rows[-1])
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
