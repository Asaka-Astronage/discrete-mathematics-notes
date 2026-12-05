# numerical check of (KB-7.2): for G^2-valued (A,B), P=A+B, Q=A-B, pi=P mod 2G,
#  LHS = 1/2 E_p d[A|P=p ; B|P=p] + 1/2 E_q d[A|Q=q ; -B|Q=q]
#  RHS = 2 I(A:B) + I(P:Q|pi) + H(pi) - H(A,B|P,Q)
# groups: Z (support {0..n-1}) and F_2^2 (xor).   d[X;Y]=H(X-Y)-H(X)/2-H(Y)/2 with independent copies.
import numpy as np, json
def H(p):
    p=np.asarray(p,float).ravel(); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def check(J,grp,n):
    add=(lambda a,b:a^b) if grp=='F2' else (lambda a,b:a+b)
    sub=(lambda a,b:a^b) if grp=='F2' else (lambda a,b:a-b)
    neg=(lambda a:a) if grp=='F2' else (lambda a:-a)
    par=(lambda a:a) if grp=='F2' else (lambda a:a%2)
    from collections import defaultdict
    def Hd(d): return H(list(d.values()))
    pA=J.sum(1); pB=J.sum(0); I=H(pA)+H(pB)-H(J)
    dP=defaultdict(float); dQ=defaultdict(float); dPQ=defaultdict(float); dpi=defaultdict(float); dPpi=defaultdict(float); dQpi=defaultdict(float)
    for a in range(n):
        for b in range(n):
            w=J[a,b]
            if w==0: continue
            p=add(a,b); q=sub(a,b); dP[p]+=w; dQ[q]+=w; dPQ[(p,q)]+=w; dpi[par(p)]+=w
    IPQ=Hd(dP)+Hd(dQ)-Hd(dPQ); d2=IPQ-Hd(dpi); t=H(J)-Hd(dPQ)
    def dist(x,y):  # x,y dict value->prob ; d[X;Y]
        c=defaultdict(float)
        for u,pu in x.items():
            for v,pv in y.items(): c[sub(u,v)]+=pu*pv
        return Hd(c)-0.5*Hd(x)-0.5*Hd(y)
    lhs=0
    for which,dd,flip in (('P',dP,False),('Q',dQ,True)):
        for z,pz in dd.items():
            xa=defaultdict(float); xb=defaultdict(float)
            for a in range(n):
                for b in range(n):
                    if J[a,b]>0 and (add(a,b) if which=='P' else sub(a,b))==z:
                        xa[a]+=J[a,b]/pz; xb[neg(b) if flip else b]+=J[a,b]/pz
            lhs+=0.5*pz*dist(xa,xb)
    rhs=2*I+d2+Hd(dpi)-t
    return lhs,rhs,I,d2,Hd(dpi),t
rng=np.random.default_rng(7); rows=[]; worst={}
for grp,n in (('Z',5),('Z',8),('F2',4)):
    m=-1e9
    for trial in range(400):
        kind=trial%4
        if kind==0: J=rng.dirichlet(np.ones(n*n)*rng.choice([0.1,1,5])).reshape(n,n)
        elif kind==1: J=np.outer(rng.dirichlet(np.ones(n)),rng.dirichlet(np.ones(n)))
        elif kind==2: J=np.outer(rng.dirichlet(np.ones(n)*0.2),rng.dirichlet(np.ones(n)*0.2))*(1+0.3*rng.random((n,n))); J/=J.sum()
        else:
            J=rng.dirichlet(np.ones(n*n)*0.05).reshape(n,n); J[J<1e-3]=0; J/=J.sum()
        l,r,I,d2,hp,t=check(J,grp,n)
        if l-r>m: m=l-r; worst[(grp,n)]=(l,r,I,d2,hp,t)
    l,r,I,d2,hp,t=worst[(grp,n)]
    row={"id":f"KB72_check:group={grp},n={n},trials=400","max_LHS_minus_RHS":m,"at_LHS":l,"at_RHS":r,"I_AB":I,"delta2":d2,"H_pi":hp,"t_kernel":t}
    print(row); rows.append(row)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
