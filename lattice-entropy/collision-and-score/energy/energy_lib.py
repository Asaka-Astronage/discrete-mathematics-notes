import numpy as np, json, itertools, sys
from scipy.optimize import minimize
rng=np.random.default_rng(20261206)
rows=[]
def FR(p):
    f=np.abs(np.fft.fftn(p))**2; rho=np.fft.ifftn(f).real; return f,rho
def J(p1,p2):
    f1,r1=FR(p1); f2,r2=FR(p2)
    return np.mean(f1**2*f2**2)*np.sum((r1*r2)**2)/np.sum(r1*r2)**4
def d2(p,q):
    f,_=FR(p); g,_=FR(q)
    return -np.log(np.mean(f*g))+0.5*np.log(np.mean(f))+0.5*np.log(np.mean(g))
def sm(v,shape):
    e=np.exp(v-v.max()); return (e/e.sum()).reshape(shape)
def minJ(shape,iid,starts=40):
    n=int(np.prod(shape)); best=(9,None)
    for s in range(starts):
        v0=rng.normal(size=n*(1 if iid else 2))*rng.choice([0.3,1,3])
        fun=(lambda v: J(sm(v,shape),sm(v,shape))) if iid else (lambda v: J(sm(v[:n],shape),sm(v[n:],shape)))
        r=minimize(fun,v0,method='L-BFGS-B',options={'maxiter':300})
        if r.fun<best[0]: best=(r.fun,r.x)
    return best
def onZ(w,N=4096):
    p=np.zeros(N); w=np.asarray(w,float); p[:len(w)]=w/w.sum(); return p
def shan(p):
    p=p[p>1e-300]; return -np.sum(p*np.log(p))
def kS(p,q):
    r=np.fft.ifft(np.fft.fft(p)*np.conj(np.fft.fft(q))).real; r=np.clip(r,0,None)
    return shan(r)-0.5*shan(p)-0.5*shan(q)
def gauss(s,L=None):
    L=L or int(12*s)+2; x=np.arange(-L,L+1); return np.exp(-x**2/(2*s*s))
