# First variation of tau = d[X1;X2] + eta d[X0;X1] + eta d[X0;X2] at an extremal pair.
# Z: X1=X2=discrete Gauss(sigma), perturb X1 -> G(1+eps*u), u = quartic polynomial orthogonal to {1,x,x^2} under G.
# F2^3: X1=X2=U_H (H = {0..3}), perturb inside H. Compare d/d eps of k and of d[X0;X1] (central differences).
import numpy as np, json
def H(p):
    p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
rows=[]
def dZ(p,q):  # Ruzsa distance on Z, arrays on same symmetric grid
    return H(np.convolve(p,q[::-1]))-0.5*H(p)-0.5*H(q)
for sigma,R in ((3.0,30),(3.0,36),(5.0,45)):
    x=np.arange(-R,R+1).astype(float); G=np.exp(-x**2/(2*sigma**2)); G/=G.sum()
    # Gram-Schmidt for polynomials 1,x,x^2,x^3,x^4 under G
    basis=[]
    for deg in range(5):
        v=x**deg
        for b in basis: v=v-(G*v*b).sum()*b
        v=v/np.sqrt((G*v*v).sum()); basis.append(v)
    for name,X0 in (("geom0.8",np.where(x>=0,0.8**np.clip(x,0,None),0.0)),("unif[-2s,2s]",(abs(x)<=2*sigma)*1.0),("G_same",G.copy())):
        X0=X0/X0.sum()
        for deg in (3,4):
            u=basis[deg]
            def vals(e):
                p=G*(1+e*u); p=p/p.sum()
                return dZ(p,G), dZ(X0,p)
            e=1e-3
            kp,rp=vals(e); km,rm=vals(-e); k0,r0=vals(0)
            r={"id":f"Z_firstvar:sigma={sigma},R={R},X0={name},herm={deg}","k0":k0,"dk_deps":(kp-km)/(2*e),"d2k":(kp+km-2*k0)/e**2,
               "dref_deps":(rp-rm)/(2*e),"d[X0;G]":r0}
            print(r); rows.append(r)
# F2^3
N=8
def conv(p,q):
    o=np.zeros(N)
    for i in range(N):
        for j in range(N): o[i^j]+=p[i]*q[j]
    return o
def dF(p,q): return H(conv(p,q))-0.5*H(p)-0.5*H(q)
rng=np.random.default_rng(3)
X0=rng.dirichlet(np.ones(N))
U=np.array([.25]*4+[0]*4)
u_in=np.array([1,-1,1,-1,0,0,0,0.]);
for name,mk in (("insideH",lambda e:U*(1+e*u_in)),("dust",lambda e:np.concatenate([U[:4]*(1-e),[e,0,0,0]]))):
    for e in (1e-2,1e-3,1e-4):
        p=mk(e); r={"id":f"F2_3_var:{name},eps={e}","k":dF(p,U),"dref":dF(X0,p)-dF(X0,U)}
        r["k_over_eps"]=r["k"]/e; r["dref_over_eps"]=r["dref"]/e
        print(r); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
