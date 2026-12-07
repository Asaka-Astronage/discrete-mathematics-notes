"""Additional finite reference grid with the necessary point-mass entropy test."""
from finite_laws import *
from bernoulli_grid import tau, grad
from scipy.optimize import root
sub=f2_sub(1); pgrid=np.linspace(1e-6,1-1e-6,20001)
def B(p): return np.array([1-p,p])
rows=[]
for eta in [1/9,0.3,0.5,0.7,0.9,0.99]:
    cnt=0; cntE2=0; best=None
    for q1 in np.linspace(0.01,0.49,25):
        for q2 in np.linspace(0.01,0.49,25):
            seen=set()
            for s1 in np.linspace(0.03,0.97,6):
                for s2 in np.linspace(0.03,0.97,6):
                    r=root(lambda v:grad(v,q1,q2,eta),[s1,s2])
                    if not r.success: continue
                    p1,p2=r.x
                    if not(1e-4<p1<1-1e-4 and 1e-4<p2<1-1e-4): continue
                    if np.abs(grad(r.x,q1,q2,eta)).max()>1e-9: continue
                    k=dist(sub,B(p1),B(p2))
                    key=(round(p1,4),round(p2,4))
                    if k<1e-6 or key in seen: continue
                    seen.add(key)
                    t0=tau(p1,p2,q1,q2,eta)
                    if tau(pgrid,p2,q1,q2,eta).min()<t0-1e-12 or tau(p1,pgrid,q1,q2,eta).min()<t0-1e-12: continue
                    cnt+=1
                    E2 = k <= eta*0.5*(H(B(p1))+H(B(p2)))
                    if E2:
                        cntE2+=1
                        if best is None or k>best[4]: best=(round(q1,3),round(q2,3),round(p1,5),round(p2,5),k)
    print(f"η={eta:.3f}: one-coordinate grid passes with k>0 {cnt} 個、also passing the point-mass entropy test {cntE2} 個、例 {best}")
# 具体例の照合（別の経路）
q1=q2=0.02; eta=1/9; p=0.1399196015
t_pt = tau(p,p,q1,q2,eta)
m=B(p); nu=B(q1)
t_direct = dist(sub,m,m)+2*eta*dist(sub,nu,m)
print(f"\n例 q=(0.02,0.02), η=1/9, p1=p2={p}: τ(式)={t_pt:.6f}, τ(分布で直接)={t_direct:.6f}, k={dist(sub,m,m):.6f}")
print(f"  片側だけ点質量: τ(0,p)={tau(1e-15,p,q1,q2,eta):.6f}、片側だけ一様: τ(½,p)={tau(0.5,p,q1,q2,eta):.6f}")
print(f"  両側を点質量（E2 の比較）: τ(0,0)={tau(1e-15,1e-15,q1,q2,eta):.6f}、両側を一様: τ(½,½)={tau(0.5,0.5,q1,q2,eta):.6f}")
print(f"  片側の格子での最小: min_p1 τ(p1,p)={tau(pgrid,p,q1,q2,eta).min():.6f}")
