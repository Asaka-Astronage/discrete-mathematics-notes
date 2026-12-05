# (SC) test in F_2^n: is  I1+I2+I3 >= c*k  for all independent pairs (X1,X2)?
# a,c ~ p1 ; b,d ~ p2 ; S=a+b+c+d ; U=a+b, V=c+b, W=a+c  (GGMT (3.5)-(3.7))
import numpy as np, json, sys, itertools
from scipy.optimize import minimize
def H(p):
    p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def setup(n):
    N=1<<n
    a,b,c,d=np.meshgrid(*[np.arange(N)]*4,indexing='ij')
    a,b,c,d=[x.ravel() for x in (a,b,c,d)]
    U=a^b; V=c^b; W=a^c; S=a^b^c^d
    return N,(a,b,c,d,U,V,W,S)
def quant(p1,p2,N,idx):
    a,b,c,d,U,V,W,S=idx
    w=p1[a]*p2[b]*p1[c]*p2[d]
    def Hof(*cols):
        key=np.zeros_like(a)
        for col in cols: key=key*N+col
        return H(np.bincount(key,weights=w))
    hS=Hof(S)
    def cmi(X,Y): return Hof(X,S)+Hof(Y,S)-Hof(X,Y,S)-hS
    I1=cmi(U,V); I2=cmi(U,W); I3=cmi(V,W)
    conv=np.zeros(N)
    for x in range(N):
        for y in range(N): conv[x^y]+=p1[x]*p2[y]
    k=H(conv)-0.5*H(p1)-0.5*H(p2)
    return I1,I2,I3,k,H(p1),H(p2)
def sm(z): z=z-z.max(); e=np.exp(z); return e/e.sum()
rows=[]
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
for n in (1,2,3):
    N,idx=setup(n)
    best=(1e9,None)
    for iid in (True,False):
        for trial in range(int(sys.argv[1])):
            sc=rng.choice([0.3,1,3,8])
            z0=rng.normal(size=N*(1 if iid else 2))*sc
            def f(z):
                p1=sm(z[:N]); p2=p1 if iid else sm(z[N:])
                I1,I2,I3,k,_,_=quant(p1,p2,N,idx)
                if k<1e-7: return 10.0
                return (I1+I2+I3)/k
            r=minimize(f,z0,method='Nelder-Mead',options={'maxiter':1500 if n<3 else 2500,'xatol':1e-7,'fatol':1e-10})
            if r.fun<best[0]:
                z=r.x; p1=sm(z[:N]); p2=p1 if iid else sm(z[N:])
                best=(r.fun,(iid,p1.tolist(),p2.tolist(),quant(p1,p2,N,idx)))
    iid,p1,p2,q=best[1]
    print(n,'min ratio SumI/k',best[0],'iid' if iid else 'noniid','I1,I2,I3,k,H1,H2=',q,'\n p1',np.round(p1,5),'\n p2',np.round(p2,5),flush=True)
    rows.append({"id":f"SC_F2:n={n}","min_ratio_sumI_over_k_found":best[0],"iid":iid,"p1":p1,"p2":p2,"I1":q[0],"I2":q[1],"I3":q[2],"k":q[3]})
# dust families: uniform on subgroup + mass t at one outside point
N,idx=setup(2)
for t in (1e-1,1e-2,1e-3,1e-4,1e-5):
    p=np.array([(1-t)/2,(1-t)/2,t,0.0]); q=quant(p,p,N,idx)
    print('dust t',t,'ratio',(q[0]+q[1]+q[2])/q[3],q[:4])
    rows.append({"id":f"SC_F2_dust:t={t}","ratio":(q[0]+q[1]+q[2])/q[3],"I1":q[0],"I2":q[1],"I3":q[2],"k":q[3]})
for t in (1e-1,1e-2,1e-3,1e-4,1e-5):
    p=np.array([1-t,t,0,0.0]); q=quant(p,p,N,idx)
    print('bern t',t,'ratio',(q[0]+q[1]+q[2])/q[3],q[:4])
    rows.append({"id":f"SC_F2_bern:t={t}","ratio":(q[0]+q[1]+q[2])/q[3],"I1":q[0],"I2":q[1],"I3":q[2],"k":q[3]})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
