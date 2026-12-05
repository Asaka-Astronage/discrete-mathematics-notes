# 試験3: (1) 不確定性の欠損 U(mu)=H(mu^(2))+H(p_mu)-log N（R の代理、Beckner-Hirschman の下界 log(e/2)=0.30685）
#        (2) Z/61 上で tau_2・tau_1 を X0=離散Gauss から局所降下：正の k の局所最小に止まるか
import numpy as np, json
from scipy.optimize import minimize
rows=[]
N=1<<16; x=np.arange(N); xs=np.where(x<N//2,x,x-N).astype(float); xc=np.abs(xs)
def Hs(p): p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def U(mu):
    mu=mu/mu.sum(); w=np.abs(np.fft.fft(mu))**2; p=w/w.sum(); m2=mu**2/ (mu**2).sum()
    return Hs(m2)+Hs(p)-np.log(N)
def k1(mu):
    mu=mu/mu.sum(); f=np.fft.fft(mu); s=np.clip(np.real(np.fft.ifft(f*np.conj(f))),0,None); return Hs(s)-Hs(mu)
fam={"dgauss:sigma=0.4":np.exp(-xs**2/(2*.16)),"dgauss:sigma=1":np.exp(-xs**2/2),"dgauss:sigma=6":np.exp(-xs**2/72),"dgauss:sigma=100":np.exp(-xs**2/2e4),
"unif:L=2":(x<2)*1.,"unif:L=1000":(x<1000)*1.,"triangle:L=100":np.clip(100-xc,0,None),"beta(3,3):L=100":np.clip(1-(xs/100)**2,0,None)**2,
"laplace:b=100":np.exp(-xc/100),"twobump:s=100":np.exp(-(xs-1000)**2/2e4)+np.exp(-(xs+1000)**2/2e4),"quartic:L=100":np.exp(-(xs/100)**4)}
for id,mu in fam.items():
    u=U(mu); k=k1(mu); h=Hs(mu/mu.sum())
    rows.append(dict(id="U:"+id,U=u,U_minus_log_e_over_2=u-np.log(np.e/2),k=k,k_minus_half_log2=k-.5*np.log(2),E2_pass=bool(k<=h/9)))
    print(f"{id:22s} U={u:.5f} U-0.30685={u-np.log(np.e/2):+.5f} k-b={k-.5*np.log(2):+.5f} E2={k<=h/9}")
# (2)
M=61; y=np.arange(M); ys=np.where(y<=M//2,y,y-M).astype(float); eta=1/9
def sm(z): z=z-z.max(); e=np.exp(z); return e/e.sum()
def cv(a,b): return np.clip(np.real(np.fft.ifft(np.fft.fft(a)*np.conj(np.fft.fft(b)))),0,None)
def d1(a,b): return Hs(cv(a,b))-.5*Hs(a)-.5*Hs(b)
def d2(a,b):
    A=np.abs(np.fft.fft(a))**2;B=np.abs(np.fft.fft(b))**2; return float(-np.log((A*B).sum())+.5*np.log(A.sum())+.5*np.log(B.sum()))
rng=np.random.default_rng(2)
for sig in [3.0,6.0]:
    x0=np.exp(-ys**2/(2*sig*sig)); x0/=x0.sum()
    for name,d in [("shannon",d1),("renyi2",d2)]:
        f=lambda z: d(sm(z[:M]),sm(z[M:]))+eta*d(x0,sm(z[:M]))+eta*d(x0,sm(z[M:]))
        res=[]
        for st in range(3):
            z0=np.concatenate([np.log(x0+1e-12),np.log(x0+1e-12)])+ (0 if st==0 else rng.normal(size=2*M)*0.3)
            r=minimize(f,z0,method="L-BFGS-B",bounds=[(-40,40)]*(2*M),options=dict(maxiter=400,maxfun=120000))
            a,b=sm(r.x[:M]),sm(r.x[M:]); res.append((r.fun,d(a,b),a.max(),b.max(),Hs(a)))
        t_pt=eta*(d(x0,np.eye(M)[0])*2); t_un=eta*2*d(x0,np.ones(M)/M); t_self=d(x0,x0)*(1+2*eta)
        for st,(t,k,pa,pb,ha) in enumerate(res):
            rows.append(dict(id=f"descent:{name},sigma={sig},start={st}",tau_end=float(t),k_end=float(k),pmax1=float(pa),pmax2=float(pb),H1_end=float(ha),tau_point=float(t_pt),tau_unif=float(t_un),tau_start=float(t_self)))
            print(name,sig,st,f"tau_end={t:.5f} k_end={k:.2e} pmax=({pa:.3f},{pb:.3f}) H1={ha:.3f} | tau(pt)={t_pt:.5f} tau(unif)={t_un:.5f} tau(X0,X0)={t_self:.5f}")
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
