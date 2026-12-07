# (DL) の独立な探索：F2^n（n=2,3）で  obj = max(k/Hbar, max_a (1 - j12(a)/jbar(a)))  の最小。
import numpy as np, itertools, math
from scipy.optimize import differential_evolution, minimize
L=math.log(2)
def H(p): p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def setup(n):
    N=2**n; X=np.arange(N)
    return N,X
def obj_factory(n):
    N=2**n; xs=np.arange(N)
    def soft(v): v=np.exp(v-v.max()); return v/v.sum()
    def conv(a,b):
        c=np.zeros(N)
        for y in range(N): c[xs^y]+=a*b[y]
        return c
    def JS(m,a):
        # L - H(X|pi_a X)
        seen=set(); Hc=0
        for x in range(N):
            if x in seen: continue
            y=x^a; seen|={x,y}; s=m[x]+m[y]
            if s>0: Hc+=s*H(np.array([m[x]/s,m[y]/s]))
        return L-Hc
    def f(v):
        m1=soft(v[:N]); m2=soft(v[N:])
        Z=conv(m1,m2); Hb=0.5*(H(m1)+H(m2)); k=H(Z)-Hb
        if Hb<1e-9: return 1.0
        worst=0
        for a in range(1,N):
            jb=0.5*(JS(m1,a)+JS(m2,a))
            loss=1.0 if jb<1e-12 else 1-JS(Z,a)/jb
            worst=max(worst,loss)
        return max(k/Hb,worst)
    return f,N
res_all=[]
for n in [2,3]:
    f,N=obj_factory(n)
    best=9
    for seed in range(6 if n==2 else 4):
        r=differential_evolution(f,[(-8,8)]*(2*N),seed=seed,maxiter=300 if n==2 else 200,popsize=20,tol=1e-10,polish=True)
        best=min(best,r.fun)
    res_all.append(f"n={n}: DE min obj = {best:.6f}")
    print(res_all[-1])
