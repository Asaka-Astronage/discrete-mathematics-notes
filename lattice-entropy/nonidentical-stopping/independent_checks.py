import numpy as np, math, json, random
def Hc(w,*cols):
    M=np.stack(cols,1); _,inv=np.unique(M,axis=0,return_inverse=True)
    q=np.bincount(inv.ravel(),weights=w); q=q[q>0]; return float(-(q*np.log(q)).sum())
def CMI(w,A,B,C): return Hc(w,A,C)+Hc(w,B,C)-Hc(w,A,B,C)-Hc(w,C)
def Hp(p): p=np.asarray(p,float); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def iid(p, eta=1/9):
    xs,ps=zip(*sorted(p.items())); xs=np.array(xs); ps=np.array(ps,float); ps/=ps.sum()
    X1,X2,Y1,Y2=[g.ravel() for g in np.meshgrid(xs,xs,xs,xs,indexing='ij')]
    W=np.einsum('i,j,k,l->ijkl',ps,ps,ps,ps).ravel()
    a,b,c,d=X1+X2,X1-X2,Y1+Y2,Y1-Y2; P,Q,Z,S=b+d,b-d,a-c,a+c
    J1,J2,J1p,J2p=CMI(W,Z,Q,P),CMI(W,Z,P,Q),CMI(W,S,P,Q),CMI(W,S,Q,P)
    w2=np.outer(ps,ps).ravel(); A,B=[g.ravel() for g in np.meshgrid(xs,xs,indexing='ij')]
    H=Hp(ps); k=Hc(w2,A-B)-H; km=Hc(w2,A+B)-H
    c=[2*eta*k-J1, eta*2*k-J2, 2*eta*km-J1p, 2*eta*k+2*eta*(2*eta*k-J1)/(1-eta)-J2p]
    return dict(k=k,e2_slack=eta*H-k,J_slack_min=min(c),SigmaJ_over_k=(J1+2*J2+J1p+2*J2p)/k if k>1e-12 else None)
def gauss_k(s,mean,Rs,eta=1/9):
    R=int(Rs*s)+2; cc=int(round(mean)); x=np.arange(cc-R,cc+R+1); p=np.exp(-(x-mean)**2/(2*s*s)); p/=p.sum()
    H=Hp(p); k=Hp(np.convolve(p,p[::-1]))-H; return dict(k=k,e2_slack=eta*H-k)
rows={}
rows["suite:Bernoulli(0.1)"]=iid({0:.9,1:.1})
rows["suite:Sidon 一様 {0,1,3,7,12,20}"]=iid({x:1 for x in (0,1,3,7,12,20)})
rows["E:unif12"]=iid({x:1 for x in range(12)})
rows["E:binom16"]=iid({j:math.comb(16,j) for j in range(17)})
for N in (5,10): rows[f"F:unif[0,N):N={N}"]=iid({x:1 for x in range(N)})
rows["F:binom(40,1/2)"]=iid({j:math.comb(40,j) for j in range(41)})
for s in (5.0,5.5,6.0,8.0,12.0): rows[f"gauss:sigma={s}:R=5σ"]=gauss_k(s,0.0,5.0)
rows["gauss:sigma=6:mean=0.3:R=6σ"]=gauss_k(6.0,0.3,6.0)

from pathlib import Path
import csv
with (Path(__file__).resolve().parent / "comparisons.csv").open() as reference:
    recorded = {r["id"]: r for r in csv.DictReader(reference)}
for name, checks in rows.items():
    for field, value in checks.items():
        if field in recorded[name] and value is not None:
            assert math.isclose(value, float(recorded[name][field]), abs_tol=1e-8, rel_tol=1e-8), (name, field)
for i,v in rows.items(): print(i,{a:(round(b,6) if b is not None else None) for a,b in v.items()})
def h(t): return 0.0 if t<=0 or t>=1 else -t*math.log(t)-(1-t)*math.log(1-t)
mn=1e9; arg=None
for i in range(1,401):
    t1=0.1*i/400
    for j in range(0,401):
        t2=t1*j/400; s=t1+t2-2*t1*t2
        A=h(s)-t1*t2*math.log(2)-5/9*(h(t1)+h(t2))
        if A/h(t1)<mn: mn,arg=A/h(t1),(t1,t2)
print("P2 格子：min A/h(t1) =",round(mn,4),"at",arg)
rng=np.random.default_rng(7); worst=1e9
def rand_heavy():
    L=int(rng.integers(2,30)); p=rng.dirichlet(np.full(L,float(rng.choice([0.05,0.3,1,5])))); t=float(rng.uniform(0,0.1))
    q=np.zeros(L+1); q[0]=1-t; q[1:]=t*p
    perm=rng.permutation(np.arange(-40,41))[:L]; xs=np.concatenate([[0],perm])
    lo=xs.min(); a=np.zeros(xs.max()-lo+1); np.add.at(a,xs-lo,q); return a
for _ in range(20000):
    a,b=rand_heavy(),rand_heavy(); Ha,Hb=Hp(a),Hp(b)
    if Ha+Hb<1e-12: continue
    r=(Hp(np.convolve(a,b[::-1]))-5/9*(Ha+Hb))/(Ha+Hb); worst=min(worst,r)
print("P2 乱数2万対：min (H(B)-(5/9)(H1+H2))/(H1+H2) =",round(worst,4))
w2=1e9
for _ in range(5000):
    a=rand_heavy() if rng.random()<.5 else rng.dirichlet(np.ones(int(rng.integers(2,15))))
    d=Hp(np.convolve(a,a[::-1]))-Hp(a); w2=min(w2,d-(1-a.max()**2)/6)
print("d[X;X]-(1-p*^2)/6 の最小 =",round(w2,5))
