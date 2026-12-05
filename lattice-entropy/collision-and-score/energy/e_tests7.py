import numpy as np, json
from scipy.optimize import minimize
from energy_lib import *
rows=[]
def I4(ps):  # general four laws, pairings {12|34} with {13|24}
    F=[FR(p) for p in ps]; N=np.mean(F[0][0]*F[1][0]*F[2][0]*F[3][0])*np.sum(F[0][1]*F[1][1]*F[2][1]*F[3][1])
    e=lambda i,j: np.sum(F[i][1]*F[j][1]); return np.log(N/(e(0,1)*e(2,3)*e(0,2)*e(1,3)))
def I13(p,q):  # (X1,X2,X1~,X2~) pairings {X1X2|X1~X2~} with {X1X1~|X2X2~}
    return I4([p,q,p,q])
for name,shape in [('F2^1',(2,)),('F2^2',(2,2)),('F2^3',(2,2,2)),('F2^4',(2,)*4)]:
    n=int(np.prod(shape)); b1=9;b2=9
    for s in range(12):
        r=minimize(lambda v:I13(sm(v[:n],shape),sm(v[n:],shape)),rng.normal(size=2*n)*rng.choice([0.3,1,3]),method='L-BFGS-B',options={'maxiter':400});
        if r.fun<b1: b1=r.fun; a1=(np.round(sm(r.x[:n],shape).ravel(),3),np.round(sm(r.x[n:],shape).ravel(),3))
        r=minimize(lambda v:I4([sm(v[i*n:(i+1)*n],shape) for i in range(4)]),rng.normal(size=4*n)*rng.choice([0.3,1,3]),method='L-BFGS-B',options={'maxiter':400}); b2=min(b2,r.fun)
    print(name,'min I(P1,P3)=%.6f  min I(general 4 laws)=%.6f'%(b1,b2));
    if n<=4: print('  ',a1)
    rows.append({'id':f'I_mixed_pairing:group={name}','min_I_P1P3':float(b1),'min_I_general4':float(b2)})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
