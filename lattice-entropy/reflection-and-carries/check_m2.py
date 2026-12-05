"""検算（m=2、全列挙、浮動小数）：
(a) 恒等式 BSG右辺 − δ = 2(H[T1+T2|W]−H[T3|W]) + 2H[T3|T1,T2,W] − H[T2|T1,T3,W] − H[T1|T2,T3,W]（一般の X_1≠X_2）
(b) iid なら後ろの3項が消え drift = 2(H[Z1+Z2|W]−H[Z3|W])
(c) 2進の塔：k = sum_s D[pi_s|pi_{s-1}] + sum_s I_s（Lemma 4.3、|I|=2、pi_s = mod 2^s）
"""
import numpy as np, math, itertools, json, sys
from collections import defaultdict
def H(d): return -sum(v*math.log(v) for v in d.values() if v>0)
def marg(J, f):
    o=defaultdict(float)
    for key,v in J.items(): o[f(key)]+=v
    return o
def gauss(s,R,mean=0.0):
    p={x:math.exp(-(x-mean)**2/(2*s*s)) for x in range(-R,R+1)}; z=sum(p.values()); return {x:v/z for x,v in p.items()}
def endgame(p0,p1):
    # Y00,Y01 ~ p0 ; Y10,Y11 ~ p1
    J=defaultdict(float)
    for (a,pa),(b,pb),(c,pc),(d,pd) in itertools.product(p0.items(),p0.items(),p1.items(),p1.items()):
        # a=Y00,b=Y01,c=Y10,d=Y11
        J[(a+b+c+d, c+d, b+d, c+b)] += pa*pb*pc*pd   # (W,T1,T2,T3)
    h=lambda f: H(marg(J,f))
    HW=h(lambda k:k[0])
    H1=h(lambda k:(k[0],k[1]))-HW; H2=h(lambda k:(k[0],k[2]))-HW; H3=h(lambda k:(k[0],k[3]))-HW
    H12=h(lambda k:(k[0],k[1],k[2]))-HW; H13=h(lambda k:(k[0],k[1],k[3]))-HW; H23=h(lambda k:(k[0],k[2],k[3]))-HW
    H123=H(J)-HW; HS=h(lambda k:(k[0],k[1]+k[2]))-HW
    I12=H1+H2-H12; I13=H1+H3-H13; I23=H2+H3-H23
    delta=I12+I13+I23
    bsg=3*I12+2*HS-H1-H2
    rhs=2*(HS-H3)+2*(H123-H12)-(H123-H13)-(H123-H23)
    return dict(delta=delta, bsg_minus_delta=bsg-delta, formula=rhs, two_term=2*(HS-H3), I12=I12,I13=I13,I23=I23)
def tower(p, L):
    # |I|=2, iid X1,X2 ~ p ; pi_s = mod 2^s ; D[X_I]=H(X1+X2)-H(X)
    J={(a,b):pa*pb for (a,pa) in p.items() for (b,pb) in p.items()}
    h=lambda f: H(marg(J,f))
    k=h(lambda t:t[0]+t[1])-H(p)
    Ds=[];Is=[]
    for s in range(1,L+1):
        M=2**s; M0=2**(s-1)
        # D[pi_s(X_I) | pi_{s-1}(X_I)] = H[pi_s(S) | pi_{s-1}(X1),pi_{s-1}(X2)] - (1/2) sum H[pi_s(Xi)|pi_{s-1}(Xi)]
        a=h(lambda t:((t[0]+t[1])%M, t[0]%M0, t[1]%M0)) - h(lambda t:(t[0]%M0,t[1]%M0))
        b=H(marg(p,lambda x:x%M))-H(marg(p,lambda x:x%M0))
        Ds.append(a-b)
        if s<L:
            # I[S : pi_s(X_I) | pi_s(S), pi_{s-1}(X_I)]
            c1=h(lambda t:(t[0]+t[1], t[0]%M0,t[1]%M0)); c2=h(lambda t:(t[0]%M,t[1]%M))
            c3=h(lambda t:(t[0]+t[1], t[0]%M,t[1]%M)); c4=h(lambda t:((t[0]+t[1])%M, t[0]%M0,t[1]%M0))
            Is.append(c1+c2-c3-c4)
    return k,Ds,Is
if __name__=="__main__":
    out={}
    rng=np.random.default_rng(1)
    print("(a) 一般の対（乱数の pmf、台 {0..4}）")
    for t in range(3):
        q0=rng.dirichlet(np.ones(5)); q1=rng.dirichlet(np.ones(5))
        r=endgame(dict(enumerate(q0)),dict(enumerate(q1)))
        print({k:round(v,10) for k,v in r.items()}, "誤差", abs(r['bsg_minus_delta']-r['formula']))
    print("(b) iid 離散 Gauss")
    out['m2_endgame']=[]
    for s,R in [(0.5,5),(1,8),(1,11),(2,14),(2,18)]:
        p=gauss(s,R); r=endgame(p,p); r.update(sigma=s,R=R); out['m2_endgame'].append(r)
        print(f"sigma={s} R={R} delta*={r['delta']:.3e} I12={r['I12']:.3e} BSG-delta={r['bsg_minus_delta']:.8f} 2(H12-H3)={r['two_term']:.8f} 差={r['bsg_minus_delta']-r['two_term']:.1e}")
    print("(c) 2進の塔（|I|=2、iid、D=H(X+X')-H(X)）")
    out['tower']=[]
    for s in [1,2,3,4,6,8,16]:
        for Rm in (8,10):
            R=int(Rm*s)+2; L=int(math.ceil(math.log2(4*R+2)))+1
            k,Ds,Is=tower(gauss(s,R,mean=0.3),L)
            out['tower'].append(dict(sigma=s,R=R,k=k,D_levels=Ds,I_levels=Is,resid=k-sum(Ds)-sum(Is)))
            if Rm==8: print(f"sigma={s:>2} R={R} k={k:.6f} 残差={k-sum(Ds)-sum(Is):+.1e}\n   D_s: "+" ".join(f"{v:.4f}" for v in Ds)+"\n   I_s: "+" ".join(f"{v:.4f}" for v in Is))
