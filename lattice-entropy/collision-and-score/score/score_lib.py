import numpy as np, json, itertools, sys
rng=np.random.default_rng(1)
def H(p):
    p=p[p>0]; return float(-(p*np.log(p)).sum())
class G:
    def __init__(s,N,sub): s.N=N; s.sub=sub
    def diff(s,a,b):  # law of A-B
        out=np.zeros(s.N); np.add.at(out,s.sub,np.outer(a,b)); return out
    def d(s,a,b): return H(s.diff(a,b))-0.5*H(a)-0.5*H(b)
    def pot(s,p,b,side):
        # side 1: Phi(x)=sum_y b[y]*(-log p[x-y]); side 2: Phi(y)=sum_x b[x]*(-log p[x-y])
        with np.errstate(divide='ignore'): L=-np.log(p)
        M=L[s.sub] if side==1 else L[s.sub].T
        out=np.zeros(s.N)
        for j in np.nonzero(b>0)[0]: out=out+b[j]*M[:,j]
        return out
def cyc(N):
    x=np.arange(N); return G(N,(x[:,None]-x[None,:])%N)
def f2(n):
    x=np.arange(2**n); return G(2**n,x[:,None]^x[None,:])
def tau(g,m1,m2,n1,n2,eta):
    return g.d(m1,m2)+eta*(g.d(m1,n1)+g.d(m2,n2) if eta>0 else 0)
def step(g,m1,m2,n1,n2,eta,damp=1.0):
    p12=g.diff(m1,m2)
    P1=g.pot(p12,m2,1); P2=g.pot(p12,m1,2)
    if eta>0:
        P1=P1+eta*g.pot(g.diff(m1,n1),n1,1)
        P2=P2+eta*g.pot(g.diff(m2,n2),n2,1)   # law of X2-X0_2, potential in y
    def upd(m,P):
        e=-(2/(1+eta))*P
        ok=np.isfinite(e)
        t=np.zeros_like(m); t[ok]=np.exp(e[ok]-e[ok].max()); t/=t.sum()
        if damp<1:
            u=np.zeros_like(m); ok2=ok&(m>0); u[ok2]=np.exp((1-damp)*np.log(m[ok2])+damp*np.log(t[ok2])); t=u/u.sum()
        return t
    return upd(m1,P1),upd(m2,P2)
def run(g,m1,m2,eta=0.0,iters=3000,tol=1e-13,sym=False):
    n1,n2=m1.copy(),m2.copy()
    t0=tau(g,m1,m2,n1,n2,eta); k0=g.d(m1,m2); hist=[t0]; maxinc=0.0; damp=1.0
    for it in range(iters):
        a,b=step(g,m1,m2,n1,n2,eta,damp)
        t=tau(g,a,b,n1,n2,eta)
        tries=0
        while t>hist[-1]+1e-12 and tries<12:
            if tries==0: maxinc=max(maxinc,t-hist[-1])
            damp*=0.5; a,b=step(g,m1,m2,n1,n2,eta,damp); t=tau(g,a,b,n1,n2,eta); tries+=1
        ch=np.abs(a-m1).sum()+np.abs(b-m2).sum()
        m1,m2=a,b; hist.append(t)
        if ch<tol: break
    return dict(m1=m1,m2=m2,k0=k0,k=g.d(m1,m2),tau0=t0,tau=hist[-1],its=it+1,maxinc_undamped=maxinc,damp=damp,
                trav1=g.d(n1,m1),trav2=g.d(n2,m2),H1=H(m1),H2=H(m2))
def summ(r): return {k:(float(v) if not isinstance(v,np.ndarray) else None) for k,v in r.items() if not isinstance(v,np.ndarray)}
rows=[]
def rec(id,r,extra=None):
    d=summ(r); d['id']=id
    if extra: d.update(extra)
    rows.append(d); print(id,{k:(round(v,6) if isinstance(v,float) else v) for k,v in d.items() if k!='id'}); sys.stdout.flush()
def rnd(rng, N,supp=None):
    p=rng.dirichlet(np.ones(N));
    if supp is not None:
        q=np.zeros(N); q[supp]=rng.dirichlet(np.ones(len(supp))); p=q
    return p
def unif(N,S): p=np.zeros(N); p[list(S)]=1/len(S); return p
def iscoset(g,m):
    s=m[m>0]; return bool(np.allclose(s,s[0],atol=1e-8)) and abs(g.d(m,m))<1e-8
