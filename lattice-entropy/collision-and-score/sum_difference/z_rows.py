# Z rows: iid discrete Gaussian sigma. (1) unsigned GGMT I1 = I(a+b : b+c | a+b+c+d), k=d[X;X], E2 test (eta=1/9).
# (2) W(4,3) frame: D3 = H(X1+X2-X3)-H(X) vs (1/2)log 3 ; KB: d+ + d- vs log 2
import numpy as np, json, sys
def H(p):
    p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
rows=[]
for sigma,R in ((1.5,9),(6.0,27),(6.0,33)):
    x=np.arange(-R,R+1); p=np.exp(-x**2/(2*sigma**2)); p/=p.sum(); n=len(p)
    conv=np.convolve(p,p); k=H(conv)-H(p)   # symmetric: sum=difference
    c3=np.convolve(conv,p); D3=H(c3)-H(p)
    m=2*n-1
    P=np.zeros((m,m,2*m-1))  # u=a+b idx, v=c+b idx, s idx (offsets 2R,2R,4R)
    for b in range(n):
        for a in range(n):
            u=a+b
            # c ranges n, d ranges n: v=c+b, s=u+c+d
            cc=np.arange(n)
            for c in range(n):
                P[u,c+b,u+c:u+c+n]+=p[a]*p[b]*p[c]*p
    hS=H(P.sum((0,1))); hUS=H(P.sum(1).ravel()); hVS=H(P.sum(0).ravel()); hUVS=H(P.ravel())
    I1=hUS+hVS-hUVS-hS
    E2=k<= (1/9)*H(p)
    r={"id":f"Z_dGauss_iid:sigma={sigma},R={R}","H":H(p),"k":k,"I1":I1,"sumI_3I1":3*I1,"E2_pass_eta_1_9":bool(E2),
       "D3_minus_half_log3":D3-0.5*np.log(3),"k_minus_half_log2":k-0.5*np.log(2)}
    print(r,flush=True); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
