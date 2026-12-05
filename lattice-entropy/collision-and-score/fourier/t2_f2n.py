# 試験2: F_2^n で (a) Renyi-2 版の命題2.1（tau_2 の最小点で d_2=0 か）、対照に Shannon 版。(b) 不確定性の欠損 U と k の比
import numpy as np, json, itertools, sys
from scipy.optimize import minimize
rng=np.random.default_rng(1); eta=1/9
def setup(n):
    N=1<<n; W=np.array([[(-1)**bin(a&b).count("1") for b in range(N)] for a in range(N)],float)
    # 部分群の列挙（張る集合から）
    subs=set()
    for r in range(n+1):
        for gens in itertools.combinations(range(1,N),r):
            S={0}
            for g in gens: S|={s^g for s in S}
            subs.add(frozenset(S))
    return N,W,[sorted(s) for s in subs]
def sm(z): z=z-z.max(); e=np.exp(z); return e/e.sum()
def H(p): p=p[p>1e-300]; return -(p*np.log(p)).sum()
def conv(W,a,b): return np.clip(W@((W@a)*(W@b))/len(a),0,None)
def d1(W,a,b): return H(conv(W,a,b))-.5*H(a)-.5*H(b)
def d2(W,a,b):
    A=(W@a)**2;B=(W@b)**2; return -np.log((A*B).sum())+.5*np.log(A.sum())+.5*np.log(B.sum())
def run(n,ninst,nstart,dist,tag):
    N,W,subs=setup(n); out=[]
    for inst in range(ninst):
        x01=rng.dirichlet(np.ones(N)*rng.choice([0.3,1,3])); x02=rng.dirichlet(np.ones(N)*rng.choice([0.3,1,3]))
        tau=lambda a,b: dist(W,a,b)+eta*dist(W,x01,a)+eta*dist(W,x02,b)
        f=lambda z: tau(sm(z[:N]),sm(z[N:]))
        # 剰余類の対の最良
        bc=1e9
        for S in subs:
            for a in range(N):
                for b in range(N):
                    u=np.zeros(N);v=np.zeros(N)
                    u[[s^a for s in S]]=1/len(S); v[[s^b for s in S]]=1/len(S)
                    t=tau(u,v)
                    if t<bc: bc=t;bu,bv=u,v
        best=(1e9,None)
        starts=[rng.normal(size=2*N)*rng.choice([0.3,1,3]) for _ in range(nstart)]
        starts.append(np.concatenate([np.log(bu+1e-3),np.log(bv+1e-3)]))
        starts.append(np.concatenate([np.log(x01),np.log(x02)]))
        for z0 in starts:
            r=minimize(f,z0,method="L-BFGS-B",bounds=[(-40,40)]*(2*N),options=dict(maxiter=3000,ftol=1e-15,gtol=1e-10))
            if r.fun<best[0]: best=(r.fun,r.x)
        a,b=sm(best[1][:N]),sm(best[1][N:]); k=dist(W,a,b)
        out.append(dict(id=f"{tag}:n={n},inst={inst}",tau_min_found=float(best[0]),tau_best_coset=float(bc),gap=float(bc-best[0]),k_at_min=float(k)))
    g=[o["gap"] for o in out]; kk=[o["k_at_min"] for o in out]
    print(tag,n,"max gap (coset - found):",max(g),"min gap:",min(g),"max k at min:",max(kk)); sys.stdout.flush()
    return out
rows=[]
rows+=run(2,20,12,d1,"shannon"); rows+=run(2,20,12,d2,"renyi2")
rows+=run(3,8,8,d1,"shannon"); rows+=run(3,8,8,d2,"renyi2")
bad=[r for r in rows if r["gap"]>1e-6]
for r in bad[:6]: print(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
