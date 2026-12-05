import numpy as np, json
from scipy.optimize import minimize
from energy_lib import *
rows=[]
def k2(p,q): return d2(p,q)
# (a) more groups
for name,shape in [('Z6',(6,)),('Z9',(9,)),('F3^3',(3,3,3)),('Z4^2',(4,4)),('Z2xZ6',(2,6)),('Z3xZ4',(3,4)),('Z2^2xZ4',(2,2,4)),('Z10',(10,)),('Z16',(16,)),('Z5^2',(5,5))]:
    b,x=minJ(shape,False,starts=10)
    b1,x1=minJ(shape,True,starts=10)
    rows.append({'id':f'U2minJ:group={name}','minJ_pair':float(b),'minJ_iid':float(b1)}); print(name,'pair %.8f iid %.8f'%(b,b1),flush=True)
# (c) equality cases on F2^3 : restart minimisation, report k2 at optimum
shape=(2,2,2); n=8; out=[]
for s in range(15):
    v0=rng.normal(size=16)*2
    r=minimize(lambda v: J(sm(v[:n],shape),sm(v[n:],shape)),v0,method='L-BFGS-B',options={'maxiter':2000,'ftol':1e-15,'gtol':1e-12})
    p,q=sm(r.x[:n],shape),sm(r.x[n:],shape); out.append((r.fun-1,k2(p,q),k2(p,p)))
print('F2^3 optima (J-1, d2[p;q], d2[p;p]):',[tuple(float('%.2e'%t) for t in o) for o in out])
rows.append({'id':'U2eq:group=F2^3,starts=15','max_d2_pq_at_optimum':float(max(o[1] for o in out)),'max_Jm1':float(max(o[0] for o in out))})
# (d) stability on F2^n : inf of logJ/k2 and logJ/k2^2 (iid and pair)
for shape in [(2,),(2,2,2),(2,2,2,2)]:
    n=int(np.prod(shape)); m1=9;m2=9
    for t in range(30000):
        a=rng.dirichlet(np.ones(n)*rng.choice([0.02,0.1,0.5,2])).reshape(shape); b=rng.dirichlet(np.ones(n)*rng.choice([0.02,0.1,0.5,2])).reshape(shape)
        if t%2: b=a
        kk=k2(a,b); lj=np.log(J(a,b))
        if kk>1e-6: m1=min(m1,lj/kk); m2=min(m2,lj/kk**2)
    rows.append({'id':f'U2stab:shape={shape},n=30000','min_logJ_over_k2':float(m1),'min_logJ_over_k2sq':float(m2)}); print('stab',shape,m1,m2,flush=True)
# near-coset perturbation on F2^3: p=(1-e)u_H + e*noise
H=np.zeros((2,2,2)); H[0,:,:]=0.25
for e in (1e-1,1e-2,1e-3):
    nz=rng.dirichlet(np.ones(8)).reshape(2,2,2); p=(1-e)*H+e*nz
    print('pert',e,'logJ=%.3e k2=%.3e ratio logJ/k2^2=%.3f'%(np.log(J(p,p)),k2(p,p),np.log(J(p,p))/k2(p,p)**2))
    rows.append({'id':f'U2pert:F2^3,eps={e}','logJ':float(np.log(J(p,p))),'k2':float(k2(p,p))})
# (b) inf J on Z: supports m in Z/N no wrap
for m,N in [(6,64),(12,128),(20,256)]:
    best=9
    for iid in (True,False):
        for s in range(8):
            v0=rng.normal(size=m*(1 if iid else 2))*rng.choice([0.3,1])
            def fun(v):
                p=np.zeros(N); p[:m]=sm(v[:m],(m,)); q=p
                if not iid: q=np.zeros(N); q[:m]=sm(v[m:],(m,))
                return J(p,q)
            r=minimize(fun,v0,method='L-BFGS-B',options={'maxiter':500})
            if r.fun<best: best=r.fun; arg=(iid,np.round(sm(r.x[:m],(m,)),3), None if iid else np.round(sm(r.x[m:],(m,)),3))
    rows.append({'id':f'ZinfJ:support={m}','minJ':float(best),'iid_at_min':bool(arg[0])}); print('Z support',m,'min J=%.6f'%best,arg,flush=True)
# triangle: adversarial minimisation of slack
for shape in [(2,2,2),(7,),(3,3)]:
    n=int(np.prod(shape)); w=9
    for s in range(15):
        r=minimize(lambda v: d2(sm(v[:n],shape),sm(v[n:2*n],shape))+d2(sm(v[n:2*n],shape),sm(v[2*n:],shape))-d2(sm(v[:n],shape),sm(v[2*n:],shape)), rng.normal(size=3*n)*2,method='L-BFGS-B',options={'maxiter':400})
        w=min(w,r.fun)
    rows.append({'id':f'tri_d2_adv:shape={shape}','min_slack':float(w)}); print('tri adv',shape,w,flush=True)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
