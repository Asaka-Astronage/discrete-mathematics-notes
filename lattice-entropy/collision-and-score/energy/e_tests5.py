import numpy as np, json
from scipy.optimize import minimize
from energy_lib import *

rows=[]
from fibre_lib import parts, comp, cr
for name,shape in [('F2^1',(2,)),('F2^2',(2,2)),('F2^3',(2,2,2)),('F2^4',(2,)*4),('F2^5',(2,)*5),('Z3',(3,)),('F3^2',(3,3)),('Z4',(4,)),('Z4^2',(4,4)),('Z5',(5,)),('Z7',(7,)),('Z11',(11,))]:
    n=int(np.prod(shape)); best=-9; arg=None
    for iid in (True,False):
        for s in range(16 if n<=16 else 6):
            v0=rng.normal(size=n*(1 if iid else 2))*rng.choice([0.3,1,3])
            fun=(lambda v:-cr(sm(v,shape),sm(v,shape))) if iid else (lambda v:-cr(sm(v[:n],shape),sm(v[n:],shape)))
            r=minimize(fun,v0,method='Nelder-Mead' if n<=4 else 'L-BFGS-B',options={'maxiter':3000 if n<=4 else 400})
            if -r.fun>best:
                best=-r.fun; P=sm(r.x[:n],shape); Q=P if iid else sm(r.x[n:],shape); arg=(iid,comp(P,Q),np.round(P.ravel(),3),np.round(Q.ravel(),3))
    print(name,'sup dfib(sum pair)/k = %.6f'%best,'iid' if arg[0] else 'pair','(k,dfib_of_sum,dsumsum)=',tuple(round(float(x),5) for x in arg[1]),flush=True)
    if n<=9: print('   ',arg[2],arg[3])
    rows.append({'id':f"S4pp:group={name}",'sup_ratio':float(best),'k':float(arg[1][0])})
# random sampling F2^4/F2^6 for sup
for shape in [(2,)*4,(2,)*6]:
    n=int(np.prod(shape)); m=0
    for t in range(20000):
        a=rng.dirichlet(np.ones(n)*rng.choice([0.02,0.1,0.5,2,10])).reshape(shape); b=a if t%2 else rng.dirichlet(np.ones(n)*rng.choice([0.02,0.1,0.5,2,10])).reshape(shape)
        m=max(m,cr(a,b))
    print('rand',shape,m); rows.append({'id':f'S4pp_rand:shape=F2^{len(shape)},n=20000','sup_ratio':float(m)})
x=np.arange(-100,101)
for nm,w in [('dgauss6',gauss(6)),('unif100',[1]*100),('bern',[1,1]),('unif3',[1,1,1]),('g8_skew',np.exp(-x**2/128.)*(1+0.5*np.tanh(x/8.))),('tri50',np.convolve([1]*50,[1]*50)),('g8_cos3',np.exp(-x**2/128.)*(1+0.3*np.cos(2*np.pi*x/3))),('g8_parity',np.exp(-x**2/128.)*(1+0.3*(-1.0)**x)),('2bumps',np.exp(-x**2/128.)+np.exp(-(x-40)**2/128.))]:
    p=onZ(w,8192); k,df,ds=comp(p,p); print('Z',nm,'k=%.5f dfib(sum)/k=%.5f'%(k,df/k)); rows.append({'id':f'S4pp_Z:dist={nm}','k':float(k),'ratio':float(df/k)})
p,q=onZ(gauss(6,200),8192),onZ(gauss(12,200),8192); k,df,ds=comp(p,q); print('Z gauss pair 6,12 k=%.5f ratio=%.5f'%(k,df/k)); rows.append({'id':'S4pp_Z:gausspair=(6,12)','k':float(k),'ratio':float(df/k)})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
