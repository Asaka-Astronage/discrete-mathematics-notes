# (K*) test on Z, iid pair X1=X2=p:  delta1 = I(a+b : b+c | S),  delta2 = I(a-c : b-d | S, parity of (a-c)) ,
#  delta2u = I(a-c : b-d | S) ;  k = d[X;X] ; E2: k <= eta*H(X), eta=1/9.   S=a+b+c+d.
import numpy as np, json
def H(p):
    p=np.asarray(p).ravel(); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def run(name,p):
    n=len(p); eta=1/9
    k=H(np.convolve(p,p[::-1]))-H(p)
    # J[A,s]: A=a-c index (a-c+n-1), s=a+c index
    J=np.zeros((2*n-1,2*n-1))
    for a in range(n):
        for c in range(n): J[a-c+n-1,a+c]+=p[a]*p[c]
    m=2*n-1
    hS=0;hAS=0;hBS=0;hABS=0; hSp=0; hASp=0; hBSp=0
    PS=np.zeros(2*m-1)
    ent=lambda q: float(-(q[q>1e-300]*np.log(q[q>1e-300])).sum())
    par=(np.arange(m)-(n-1))%2
    for S in range(2*m-1):
        lo=max(0,S-(m-1)); hi=min(m-1,S)
        s1=np.arange(lo,hi+1)
        M=J[:,s1]@J[:,S-s1].T      # M[A,B]
        hABS+=ent(M); hAS+=ent(M.sum(1)); hBS+=ent(M.sum(0)); PS[S]=M.sum()
        # with parity of A (note parity(B)=parity(S)-parity(A) is then determined)
        for e in (0,1):
            Me=M[par==e,:]; hSp+=ent(np.array([Me.sum()])); hASp+=0; hBSp+=ent(Me.sum(0))
    hS=ent(PS)
    d2u=hAS+hBS-hABS-hS
    # conditional on (S,parity A): H(A,S,par)=hAS ; H(B,S,par)=hBSp ; H(A,B,S)=hABS ; H(S,par)=hSp
    d2=hAS+hBSp-hABS-hSp
    # delta1 via direct 3-array (u=a+b,v=c+b,s)
    P=np.zeros((m,m,2*m-1))
    for b in range(n):
        for a in range(n):
            for c in range(n):
                P[a+b,c+b,a+b+c:a+b+c+n]+=p[a]*p[b]*p[c]*p
    d1=ent(P.sum(1))+ent(P.sum(0))-ent(P)-ent(P.sum((0,1)))
    r={"id":f"Z_Kstar:{name}","H":H(p),"k":k,"k_minus_b":k-0.5*np.log(2),"eta_k":eta*k,"E2_pass":bool(k<=eta*H(p)),
       "delta1_I(a+b:b+c|S)":d1,"delta2u_I(a-c:b-d|S)":d2u,"delta2_I(a-c:b-d|S,par)":d2,"ratio_delta2_over_eta_k":d2/(eta*k),"ratio_delta1_over_eta_k":d1/(eta*k)}
    print(r,flush=True); return r
rows=[]
x=np.arange(-30,31).astype(float); z=x/6.0
G=np.exp(-z**2/2); G/=G.sum(); rows.append(run("dGauss,sigma=6,R=30",G))
for c3,c4 in ((-0.00624,0.00028),(-0.03,0.0),(0.0,-0.02)):
    lp=-z**2/2+c3*z**3+c4*z**4-1e-3*z**6*(abs(c3)+abs(c4)); p=np.exp(lp-lp.max()); p/=p.sum()
    rows.append(run(f"skewG,sigma=6,c3={c3},c4={c4}",p))
for N in (30,60):
    rows.append(run(f"unif_interval,N={N}",np.ones(N)/N))
t=np.r_[np.arange(1,21),np.arange(19,0,-1)].astype(float); rows.append(run("triangle,N=39",t/t.sum()))
mix=0.5*np.exp(-(x+8)**2/(2*16))+0.5*np.exp(-(x-8)**2/(2*16)); rows.append(run("bimodal,sep=16,sigma=4",mix/mix.sum()))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
