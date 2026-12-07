"""Sum/difference mutual information in odd order, with an even-order control."""
import numpy as np, itertools
rng=np.random.default_rng(1)
def H(p):
    p=np.asarray(p,float).ravel(); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def joint_sum_diff(a,b,shape):
    G=list(itertools.product(*[range(m) for m in shape]))
    J={}
    for x in G:
        for y in G:
            s=tuple((xi+yi)%m for xi,yi,m in zip(x,y,shape)); t=tuple((xi-yi)%m for xi,yi,m in zip(x,y,shape))
            J[(s,t)]=J.get((s,t),0)+a[x]*b[y]
    S={};T={}
    for (s,t),v in J.items(): S[s]=S.get(s,0)+v; T[t]=T.get(t,0)+v
    return H(list(J.values())),H(list(S.values())),H(list(T.values()))
def neg(b,shape):
    out=np.zeros(shape)
    for x in itertools.product(*[range(m) for m in shape]):
        out[tuple((-xi)%m for xi,m in zip(x,shape))]=b[x]
    return out
def d(a,b,shape):
    _,_,hT=joint_sum_diff(a,b,shape); return hT-0.5*H(a)-0.5*H(b)
for shape in [(5,5),(3,3,3),(7,)]:
    worst=0
    for trial in range(5):
        a=rng.random(shape)**3; a/=a.sum(); b=rng.random(shape)**3; b/=b.sum()
        hJ,hS,hT=joint_sum_diff(a,b,shape)
        I=hS+hT-hJ
        rhs=d(a,b,shape)+d(a,neg(b,shape),shape)
        worst=max(worst,abs(I-rhs))
        if trial==0: print(shape,"I(X+Y:X−Y)=%.6f  d[X;Y]+d[X;−Y]=%.6f  H(X+Y,X−Y)−H(X)−H(Y)=%.2e"%(I,rhs,hJ-H(a)-H(b)))
    print(shape,"最大の差 %.2e"%worst)
# 偶数位数（F₂²）では全単射でないので等式が崩れる（対照）
shape=(2,2); a=rng.random(shape); a/=a.sum(); b=rng.random(shape); b/=b.sum()
hJ,hS,hT=joint_sum_diff(a,b,shape); print("F₂² 対照：I=%.6f  d+d=%.6f"%(hS+hT-hJ, d(a,b,shape)+d(a,neg(b,shape),shape)))
