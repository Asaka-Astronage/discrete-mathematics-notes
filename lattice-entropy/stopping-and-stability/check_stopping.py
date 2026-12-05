import numpy as np, math, json
def H(w, *cols):
    M=np.stack(cols,1); _,inv=np.unique(M,axis=0,return_inverse=True)
    q=np.bincount(inv.ravel(),weights=w); q=q[q>0]; return float(-(q*np.log(q)).sum())
def CMI(w,A,B,C): return H(w,*A,*C)+H(w,*B,*C)-H(w,*A,*B,*C)-H(w,*C)
def run(p, fname):
    xs,ps=zip(*sorted(p.items())); xs=np.array(xs); ps=np.array(ps)/sum(ps)
    X1,X2,Y1,Y2=[g.ravel() for g in np.meshgrid(xs,xs,xs,xs,indexing='ij')]
    W=np.einsum('i,j,k,l->ijkl',ps,ps,ps,ps).ravel()
    a,b,c,d=X1+X2,X1-X2,Y1+Y2,Y1-Y2; P,Q,Z,S=b+d,b-d,a-c,a+c
    J=[CMI(W,[Z],[Q],[P]),CMI(W,[Z],[P],[Q]),CMI(W,[P],[Q],[Z]),CMI(W,[S],[P],[Q]),CMI(W,[S],[Q],[P]),CMI(W,[S],[Z],[P])]
    w2=np.outer(ps,ps).ravel(); A,B=[g.ravel() for g in np.meshgrid(xs,xs,indexing='ij')]
    k=H(w2,A-B)-H(ps*0+ps,xs)  # d[X;X] は iid なので H(X1−X2) − H(X)
    f={'mod2':P%2,'v2cap2':np.where(P%2==1,0,np.where(P%4==2,1,2))}[fname]
    F=CMI(W,[P],[Q],[f])+H(W,f,Q)-H(W,Q)
    return dict(k=k,J1=J[0],J2=J[1],J3=J[2],J1p=J[3],J2p=J[4],J3p=J[5],sumJ=sum(J),f=fname,m_rob_upper=F)
def g(s,R): return {x:math.exp(-x*x/(2*s*s)) for x in range(-R,R+1)}
rows=[]
rows.append(dict(id="unif12",**run({x:1.0 for x in range(12)},'mod2')))
rows.append(dict(id="binom16",**run({j:math.comb(16,j) for j in range(17)},'mod2')))
for t in (0.1,0.01):
    G=g(1.2,7); z=sum(G.values()); p={}
    for x,v in G.items():
        p[2*x]=p.get(2*x,0)+v/z*(1-t); p[2*x+1]=p.get(2*x+1,0)+v/z*t
    rows.append(dict(id=f"2G_1.2+Bern({t:g})",**run(p,'v2cap2')))
print(json.dumps(rows, ensure_ascii=False, indent=2))
