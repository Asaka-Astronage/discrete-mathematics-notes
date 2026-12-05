# Z, X0=geom(0.96), eta=1/9: best Gaussian pair allowing sigma1 != sigma2, vs skewed family pair (theta1, theta2 free).
import numpy as np, json
from scipy.optimize import minimize
def H(p):
    p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def dZ(p,q): return H(np.convolve(p,q[::-1]))-0.5*H(p)-0.5*H(q)
eta=1/9; rows=[]
for R in (300,360):
    x=np.arange(-R,R+1).astype(float)
    X0=np.where(x>=-50,0.96**np.clip(x+50,0,None),0.0); X0/=X0.sum()
    def fam(ls,c3,c4):
        z=(x+26)/np.exp(ls); lp=-z**2/2+c3*z**3+c4*z**4-1e-3*z**6*(abs(c3)+abs(c4)); lp-=lp.max(); p=np.exp(lp); return p/p.sum()
    def tau(p,q): return dZ(p,q)+eta*dZ(X0,p)+eta*dZ(X0,q)
    g=minimize(lambda t: tau(fam(t[0],0,0),fam(t[1],0,0)),[np.log(15),np.log(25)],method='Nelder-Mead',options={'xatol':1e-7,'fatol':1e-14,'maxiter':4000})
    f=minimize(lambda t: tau(fam(*t[:3]),fam(*t[3:])),[g.x[0],-0.006,0.0003,g.x[1],-0.006,0.0003],method='Nelder-Mead',options={'xatol':1e-7,'fatol':1e-14,'maxiter':6000,'maxfev':6000})
    r={"id":f"Z_tauMin_noniid:R={R},X0=geom0.96,eta=1/9","bestGaussPair_sigmas":[float(np.exp(g.x[0])),float(np.exp(g.x[1]))],"tau_bestGaussPair":float(g.fun),
       "tau_family_pair_min":float(f.fun),"gain":float(g.fun-f.fun),"theta":[float(t) for t in f.x]}
    print(r,flush=True); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
