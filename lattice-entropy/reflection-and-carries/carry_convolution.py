"""Independent direct convolution and finite enumeration of the carry term."""
import numpy as np, math, json, itertools
from scipy.signal import convolve
from collections import defaultdict
def H(p):
    p=np.asarray(p).ravel(); p=p[p>0]; return float(-(p*np.log(p)).sum())
def dgauss(s,R):
    x=np.arange(-R,R+1); w=np.exp(-x**2/(2*s*s)); return x,w/w.sum()
def jointWZ(x,p,coefs):
    # 2次元配列 J[w_index, z_index]、W=ΣY, Z=Σ a Y。x は連続した整数区間。
    lo=x[0]; J=np.ones((1,1))
    for a in coefs:
        K=np.zeros((len(x), a*(len(x)-1)+1))
        for t,pt in enumerate(p): K[t, a*t]+=pt
        J=convolve(J,K,method='direct')
    return J
def condH(J): return H(J)-H(J.sum(1))
def drift_iid(s,m,R):
    x,p=dgauss(s,R)
    cells=[(i,j) for i in range(m) for j in range(m)]
    JS=jointWZ(x,p,[i+j for i,j in cells]); J3=jointWZ(x,p,[(-i-j)%m for i,j in cells])
    q=p.copy()
    for _ in range(m-1): q=np.convolve(q,p)
    k=H(q)-H(p)
    return 2*(condH(JS)-condH(J3)), k
out=[]
for (s,m) in [(0.5,2),(1,2),(0.5,3),(1,3),(0.5,5)]:
    for R in (int(8*s)+2, int(12*s)+2):
        d,k=drift_iid(s,m,R); out.append((s,m,R,d,k)); print(f"sigma={s} m={m} R={R} drift*={d:.8f} drift-log2={d-math.log(2):+.3e} k={k:.6f}",flush=True)
# m=2 全列挙：Gauss 以外（suite_extra の (A) の数行）
def endgame2(p):
    J=defaultdict(float)
    for (a,pa),(b,pb),(c,pc),(d,pd) in itertools.product(p.items(),repeat=4):
        J[(a+b+c+d, c+d, b+d, b+c)]+=pa*pb*pc*pd
    def h(f):
        o=defaultdict(float)
        for kk,v in J.items(): o[f(kk)]+=v
        return H(list(o.values()))
    HW=h(lambda t:t[0]); c=lambda f:h(lambda t:(t[0],)+f(t))-HW
    H1=c(lambda t:(t[1],));H2=c(lambda t:(t[2],));H3=c(lambda t:(t[3],))
    H12=c(lambda t:(t[1],t[2]));H13=c(lambda t:(t[1],t[3]));H23=c(lambda t:(t[2],t[3]))
    HS=c(lambda t:(t[1]+t[2],))
    dl=(H1+H2-H12)+(H1+H3-H13)+(H2+H3-H23)
    S=defaultdict(float)
    for a,pa in p.items():
        for b,pb in p.items(): S[a+b]+=pa*pb
    k=H(list(S.values()))-H(list(p.values()))
    return k,dl,2*(HS-H3)
rows={"Bernoulli(0.3)":{0:0.7,1:0.3},"unif0..7":{i:1/8 for i in range(8)},"unif0..15":{i:1/16 for i in range(16)},
      "Sidon":{x:1/6 for x in [0,1,3,7,12,20]}}
b=[math.comb(16,i)/2**16 for i in range(17)]; rows["Bin(16,1/2)"]={i:b[i] for i in range(17)}
v={}
for a in range(3):
    for c2 in range(3): v[a+9*c2]=1/9
rows["{0,1,2}+9{0,1,2}"]=v
for name,p in rows.items():
    k,dl,dr=endgame2(p); print(f"{name:20s} k={k:.4f} delta*={dl:.4g} drift*={dr:.4f} drift/log2={dr/math.log(2):.4f}",flush=True)
