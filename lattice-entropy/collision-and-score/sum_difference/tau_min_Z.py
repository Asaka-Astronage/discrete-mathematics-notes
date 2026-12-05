# (A) Z: is the tau-minimizer Gaussian?  tau = d[X1;X2] + eta(d[X0;X1]+d[X0;X2]), eta=1/9, X1=X2 law (iid pair).
# family: p ∝ exp(-(x-mu)^2/(2 s^2) + c3*z^3 + c4*z^4 - |c|-guard), z=(x-mu)/s ; Gaussian = (c3,c4)=(0,0)
# (B) W(4,3) frame on Z: 4*D3 = TC(Mx mod 3) + delta_W, forms y1=b+c+d, y2=a+c-d, y3=a-b+d, y4=a+b-c
import numpy as np, json, itertools
from scipy.optimize import minimize
def H(p):
    p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def dZ(p,q): return H(np.convolve(p,q[::-1]))-0.5*H(p)-0.5*H(q)
rows=[]; b=0.5*np.log(2); eta=1/9
for R in (300,360):
    x=np.arange(-R,R+1).astype(float)
    X0=np.where(x>=-50,0.96**np.clip(x+50,0,None),0.0); X0/=X0.sum()
    def fam(th):
        mu,ls,c3,c4=th; s=np.exp(ls); z=(x-mu)/s
        lp=-z**2/2+c3*z**3+c4*z**4-1e-3*z**6*(abs(c3)+abs(c4))  # z^6 guard keeps it normalizable
        lp-=lp.max(); p=np.exp(lp); return p/p.sum()
    def tau(p): return dZ(p,p)+2*eta*dZ(X0,p)
    g=minimize(lambda t: tau(fam([t[0],t[1],0,0])),[-25,np.log(25)],method='Nelder-Mead',options={'xatol':1e-6,'fatol':1e-13,'maxiter':4000})
    pg=fam([g.x[0],g.x[1],0,0])
    f=minimize(lambda t: tau(fam(t)),[g.x[0],g.x[1],0,0],method='Nelder-Mead',options={'xatol':1e-7,'fatol':1e-14,'maxiter':20000,'maxfev':20000})
    pf=fam(f.x)
    def kb(p):  # delta_KB(X,X') = d+ + d- - H((X+X') mod 2)
        s=np.convolve(p,p); par=np.array([s[0::2].sum(),s[1::2].sum()])
        return (H(s)-H(p))+(H(np.convolve(p,p[::-1]))-H(p))-H(par)
    r={"id":f"Z_tauMin:R={R},X0=geom0.96,eta=1/9","H(X0)":H(X0),"tau_pointmass":eta*H(X0),
       "bestGauss_mu_sigma":[float(g.x[0]),float(np.exp(g.x[1]))],"tau_bestGauss":g.fun,"k_bestGauss_minus_b":dZ(pg,pg)-b,
       "family_min_theta(mu,log s,c3,c4)":[float(t) for t in f.x],"tau_family_min":f.fun,"gain":g.fun-f.fun,
       "k_min_minus_b":dZ(pf,pf)-b,"deltaKB_min":kb(pf),"deltaKB_bestGauss":kb(pg),
       "E2_k_le_etaH":bool(dZ(pf,pf)<=eta*H(pf)),"H(X1)":H(pf)}
    print(r,flush=True); rows.append(r)
# (B)
def wframe(p,x):
    n=len(p); off=-int(x[0])
    res=[(x.astype(int))%3==r for r in range(3)]
    pr=[np.where(m,p,0.0) for m in res]
    signs=[(None,1,1,1),(1,None,1,-1),(1,-1,None,1),(1,1,-1,None)]
    # marginal entropies of y_i and TC of c = y mod 3
    Hy=[]
    for sg in signs:
        cur=np.array([1.0])
        for s in sg:
            if s is None: continue
            cur=np.convolve(cur,p if s==1 else p[::-1])
        Hy.append(H(cur))
    m3=np.array([q.sum() for q in pr])
    joint={}
    for r in itertools.product(range(3),repeat=4):
        w=np.prod([m3[i] for i in r])
        c=((r[1]+r[2]+r[3])%3,(r[0]+r[2]-r[3])%3,(r[0]-r[1]+r[3])%3,(r[0]+r[1]-r[2])%3)
        joint[c]=joint.get(c,0)+w
    pc=np.array(list(joint.values())); Hc=H(pc)
    Hci=[]
    for i in range(4):
        m=np.zeros(3)
        for c,w in joint.items(): m[c[i]]+=w
        Hci.append(H(m))
    TCc=sum(Hci)-Hc
    fourD3=sum(Hy)-4*H(p)
    return fourD3,TCc,fourD3-TCc,len(joint)
for name,sigma in (("dGauss",1.5),("dGauss",4.0)):
    x=np.arange(-40,41).astype(float); p=np.exp(-x**2/(2*sigma**2)); p/=p.sum()
    a=wframe(p,x); r={"id":f"Z_Wframe:{name},sigma={sigma}","4D3":a[0],"TC_mod3":a[1],"delta_W":a[2],"2log3":2*np.log(3),"n_codewords":a[3]}
    print(r); rows.append(r)
for name,p in (("unif{0..9}",np.r_[np.ones(10),np.zeros(31)]),("bern0.5",np.r_[1,1,np.zeros(39)]),("3Z-supported unif{0,3,..,27}",np.r_[np.tile([1,0,0],10),np.zeros(11)])):
    x=np.arange(0,41).astype(float); p=p/p.sum()
    a=wframe(p,x); r={"id":f"Z_Wframe:{name}","4D3":a[0],"TC_mod3":a[1],"delta_W":a[2],"n_codewords":a[3]}
    print(r); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
