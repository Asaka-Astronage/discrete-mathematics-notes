"""追加（浮動小数、【数】）：
(A) m=2 の全列挙で、Gauss 以外の分布の (k, δ*, drift*)。drift* は BSG 右辺 − δ*（§2.2 の式）。
(B) 対称な代表元 {-(m-1)/2..(m-1)/2}（m 奇数）での drift*（FFT）。
(C) 2次元的な分布 X = a + N b（a,b 独立な離散 Gauss）での drift*（FFT、m=2,3）。
"""
import math, json, itertools, numpy as np
from collections import defaultdict
from check_m2 import endgame, gauss, H
import carry_drift as cd

def norm(p):
    s=sum(p.values()); return {k:v/s for k,v in p.items() if v>0}
def conv(p,q):
    o=defaultdict(float)
    for a,u in p.items():
        for b,v in q.items(): o[a+b]+=u*v
    return dict(o)
out={}
print("(A) m=2 全列挙")
suite={
 "点質量":{0:1.0},
 "Bernoulli(0.3)":{0:.7,1:.3},
 "一様{0..7}":norm({x:1 for x in range(8)}),
 "一様{0..15}":norm({x:1 for x in range(16)}),
 "二項B(16,1/2)":{k:math.comb(16,k)/2**16 for k in range(17)},
 "Gauss s=1.5 (R=9)":gauss(1.5,9),
 "Gauss s=1.5 (R=11)":gauss(1.5,11),
 "2G: 2*Gauss s=1.5":{2*x:v for x,v in gauss(1.5,9).items()},
 "偶奇の傾き G1.5*(1+0.3(-1)^x)":norm({x:v*(1+0.3*(-1)**x) for x,v in gauss(1.5,9).items()}),
 "Gauss1.5+塵1%":norm({**{x:0.99*v for x,v in gauss(1.5,9).items()}, 40:0.005,-40:0.005}),
 "Sidon{0,1,3,7,12,20}":norm({x:1 for x in (0,1,3,7,12,20)}),
 "2次元 a+7b (a,b~G0.7,|.|<=2)":conv(gauss(0.7,2),{7*x:v for x,v in gauss(0.7,2).items()}),
 "一様{0,1,2}+9*一様{0,1,2}":norm({a+9*b:1 for a in range(3) for b in range(3)}),
}
rowsA=[]
for nm,p in suite.items():
    k=H(conv(p,p))-H(p); r=endgame(p,p)
    rowsA.append(dict(name=nm,k=k,HX=H(p),delta=r['delta'],drift=r['bsg_minus_delta'],two_term=r['two_term']))
    print(f"{nm:34s} H={H(p):.4f} k={k:.5f} δ*={r['delta']:.3e} drift*={r['bsg_minus_delta']:.5f} drift/log2={r['bsg_minus_delta']/math.log(2):.4f} 2mdrift={4*r['bsg_minus_delta']:.4f}")
out['suite_m2']=rowsA

def drift_general(x, p, m, reps, T=10):
    """任意の 1 次元 pmf（x: 整数の配列, p）と代表元 reps（長さ m、reps[i] ≡ i mod m）での drift* = 2(H[Z1+Z2|W]-H[Z3|W])。"""
    mu=float((x*p).sum()); sd=math.sqrt(float(((x-mu)**2*p).sum()))
    I=[(i,j) for i in range(m) for j in range(m)]
    c12=[reps[i]+reps[j] for i,j in I]; r3=[reps[(-i-j)%m] for i,j in I]
    assert all((a+b)%m==0 for a,b in zip(c12,r3))
    res=[]
    for co in (c12,r3):
        sdZ=sd*math.sqrt(sum(t*t for t in co)); sdW=sd*m
        N1=cd.pow2(2*T*sdZ+8+2*abs(mu)*abs(sum(co))); N0=min(N1,cd.pow2(2*T*sdW+8+2*abs(mu)*m*m)); r=N1//N0
        buf=np.zeros(N1,dtype=complex); np.add.at(buf, x%N1, p.astype(complex)); phi=np.fft.fft(buf)
        a=np.arange(N0)[:,None]*r; b=np.arange(N1)[None,:]
        acc=np.ones((N0,N1),dtype=complex)
        vals,cnt=np.unique(np.array(co),return_counts=True)
        for c,n in zip(vals,cnt): acc*=phi[(a+int(c)*b)%N1]**int(n)
        res.append(cd.cond_entropy(np.fft.ifft2(acc).real)[0])
    return 2*(res[0]-res[1])
print("(B) 対称な代表元（m 奇数）と標準の代表元")
rowsB=[]
for m in (3,5):
    sym=[i if i<=(m-1)//2 else i-m for i in range(m)]
    for s in (0.5,1,2,4):
        for Rm in (8,12):
            R=int(math.ceil(Rm*s))+2; x,p=cd.gauss(s,R)
            d_sym=drift_general(x,p,m,sym); d_std=drift_general(x,p,m,list(range(m)))
            rowsB.append(dict(m=m,sigma=s,R=R,drift_sym=d_sym,drift_std=d_std))
            if Rm==8: print(f"m={m} σ={s}: 対称 drift*={d_sym:.8f}  標準 drift*={d_std:.8f}  log2={math.log(2):.8f}")
out['sym_reps']=rowsB
print("(C) 2次元的 X=a+N b")
rowsC=[]
for (s,N) in [(1,16),(1,64),(2,64)]:
    for Rm in (8,11):
        R=int(Rm*s)+1; xs,ps=cd.gauss(s,R)
        d=defaultdict(float)
        for a,u in zip(xs,ps):
            for b,v in zip(xs,ps): d[int(a+N*b)]+=u*v
        x=np.array(sorted(d)); p=np.array([d[t] for t in x])
        HX=cd.H(p); k2=cd.H(np.convolve(*(2*[np.bincount(x-x.min(),weights=p)])))-HX
        for m in (2,3):
            dr=drift_general(x,p,m,list(range(m)),T=8)
            rowsC.append(dict(sigma=s,N=N,R=R,m=m,drift=dr,k2=k2,HX=HX))
            if Rm==8: print(f"σ={s} N={N} m={m}: H(X)={HX:.4f} H(X+X')-H(X)={k2:.5f} drift*={dr:.6f} drift/log2={dr/math.log(2):.4f}")
out['two_dim']=rowsC
