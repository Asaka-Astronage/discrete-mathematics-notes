import numpy as np, json
from scipy.optimize import minimize
from energy_lib import *

rows=[]
def parts(p,q):
    f1,_=FR(p); f2,_=FR(q)
    k=d2(p,q); ds=-np.log(np.mean(f1**2*f2**2)/np.mean(f1*f2)); lj=np.log(J(p,q)); return k,ds,2*k-ds-lj,lj
def ratio(p,q):
    k,ds,df,lj=parts(p,q); return min(ds,df)/k if k>1e-5 else 0.0
# S4': sup of min(d_sum,d_fib)/k
for name,shape in [('F2^1',(2,)),('F2^2',(2,2)),('F2^3',(2,2,2)),('F2^4',(2,)*4),('F2^5',(2,)*5),('Z3',(3,)),('F3^2',(3,3)),('Z4',(4,)),('Z5',(5,)),('Z7',(7,)),('Z11',(11,))]:
    n=int(np.prod(shape)); best=0; arg=None
    for iid in (True,False):
        for s in range(14 if n<=16 else 6):
            v0=rng.normal(size=n*(1 if iid else 2))*rng.choice([0.3,1,3])
            fun=(lambda v:-ratio(sm(v,shape),sm(v,shape))) if iid else (lambda v:-ratio(sm(v[:n],shape),sm(v[n:],shape)))
            r=minimize(fun,v0,method='Nelder-Mead' if n<=4 else 'L-BFGS-B',options={'maxiter':3000 if n<=4 else 400})
            if -r.fun>best:
                best=-r.fun; P=sm(r.x[:n],shape); Q=P if iid else sm(r.x[n:],shape); arg=(iid,parts(P,Q),np.round(P.ravel(),3),np.round(Q.ravel(),3))
    print(name,'sup min(dsum,dfib)/k = %.6f'%best,'iid' if arg[0] else 'pair','(k,dsum,dfib,logJ)=',tuple(round(float(x),5) for x in arg[1]),flush=True)
    if n<=8: print('   ',arg[2],arg[3])
    rows.append({'id':f"S4prime:group={name}",'sup_ratio':float(best),'k':float(arg[1][0]),'dsum':float(arg[1][1]),'dfib':float(arg[1][2]),'logJ':float(arg[1][3])})
# Z: gaussians and others
x=np.arange(-100,101)
for nm,w in [('dgauss6',gauss(6)),('dgauss12',gauss(12)),('unif100',[1]*100),('bern',[1,1]),('g8_skew',np.exp(-x**2/128.)*(1+0.5*np.tanh(x/8.))),('tri50',np.convolve([1]*50,[1]*50))]:
    p=onZ(w); k,ds,df,lj=parts(p,p); print('Z',nm,'k=%.5f dsum/k=%.5f dfib/k=%.5f logJ=%.2e'%(k,ds/k,df/k,lj)); rows.append({'id':f'S4prime_Z:dist={nm}','k':float(k),'dsum_over_k':float(ds/k),'dfib_over_k':float(df/k)})
p,q=onZ(gauss(6,200)),onZ(gauss(12,200)); k,ds,df,lj=parts(p,q); print('Z gauss pair 6,12 k=%.5f dsum/k=%.5f dfib/k=%.5f'%(k,ds/k,df/k)); rows.append({'id':'S4prime_Z:gausspair=(6,12)','k':float(k),'dsum_over_k':float(ds/k),'dfib_over_k':float(df/k)})
# triangle in Z : X=U[0,N), Z=U(N*[0,N)), Y=mixture
for N in (4,8,16):
    M=4096; X=np.zeros(M); Z=np.zeros(M); X[:N]=1./N; Z[np.arange(N)*N]=1./N; Y=(X+Z)/2
    print('Z mix tri N=%d d2XY=%.4f d2YZ=%.4f d2XZ=%.4f'%(N,d2(X,Y),d2(Y,Z),d2(X,Z))); rows.append({'id':f'tri_mix_Z:N={N}','d2XY':float(d2(X,Y)),'d2YZ':float(d2(Y,Z)),'d2XZ':float(d2(X,Z))})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
