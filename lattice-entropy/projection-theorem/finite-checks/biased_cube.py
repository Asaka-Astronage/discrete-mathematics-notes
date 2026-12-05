# X = V eps, eps は Bernoulli(p) の D 個、V: Z^D -> Z^d。
# 幾何（単射・法線の全列挙・衝突差の階数）は整数の厳密計算。エントロピーは浮動小数（区分：数値）。
import itertools, math, random, sys
from fractions import Fraction
from math import gcd, log
def ent(ps): return -sum(q*log(q) for q in ps if q>0)
def h(p): return ent([p,1-p])
def g(p): return ent([(1-p)**2,2*p*(1-p),p*p])-h(p)
B=log(2)/2
def rank(rows):
    rows=[[Fraction(x) for x in r] for r in rows]; rk=0; n=len(rows[0]) if rows else 0
    for col in range(n):
        piv=None
        for i in range(rk,len(rows)):
            if rows[i][col]!=0: piv=i;break
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        for i in range(len(rows)):
            if i!=rk and rows[i][col]!=0:
                f=rows[i][col]/rows[rk][col]; rows[i]=[x-f*y for x,y in zip(rows[i],rows[rk])]
        rk+=1
        if rk==len(rows): break
    return rk
def prim(a):
    gg=0
    for x in a: gg=gcd(gg,abs(x))
    a=tuple(x//gg for x in a)
    for x in a:
        if x!=0:
            if x<0: a=tuple(-y for y in a)
            break
    return a
def apply(V,c,d): return tuple(sum(ci*v[k] for ci,v in zip(c,V)) for k in range(d))
def run(d,D,p,seed,R=10**4):
    rnd=random.Random(seed)
    while True:
        V=[tuple(rnd.randint(-R,R) for _ in range(d)) for _ in range(D)]
        im={apply(V,c,d) for c in itertools.product(range(3),repeat=D)}
        if len(im)==3**D: break     # {0,1,2}^D 上で単射（厳密）
    X={}
    for e in itertools.product([0,1],repeat=D):
        X[apply(V,e,d)]=math.prod(p if t else 1-p for t in e)
    assert len(X)==2**D
    S={}
    for x,u in X.items():
        for y,w in X.items():
            z=tuple(s+t for s,t in zip(x,y)); S[z]=S.get(z,0)+u*w
    Delta=ent(S.values())-ent(X.values())
    # 衝突差 c in {-1,0,1}^D（符号を除く）とその像
    cs=[c for c in itertools.product([-1,0,1],repeat=D) if any(c) and next(x for x in c if x)>0]
    imgs=[apply(V,c,d) for c in cs]
    normals=set()
    if d==2:
        for x in imgs: normals.add(prim((x[1],-x[0])))
    else:
        for i in range(len(imgs)):
            x=imgs[i]
            for j in range(i+1,len(imgs)):
                y=imgs[j]
                a=(x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
                if any(a): normals.add(prim(a))
        # 像が平行な独立な c の組が無いこと（直線型の射影の分割が自明＝2点類のみ、の確認）
        dirs={}
        for c,x in zip(cs,imgs): dirs.setdefault(prim(x),[]).append(c)
        par=max(len(v) for v in dirs.values())
    mn=float('inf'); arg=None; maxr=0; hist={}
    for a in normals:
        q={}
        for x,u in X.items():
            s=sum(ai*xi for ai,xi in zip(a,x)); q[s]=q.get(s,0)+u
        e=ent(q.values())
        coll=[c for c,x in zip(cs,imgs) if sum(ai*xi for ai,xi in zip(a,x))==0]
        r=rank(coll); maxr=max(maxr,r); hist[r]=hist.get(r,0)+1
        # 紙の下界 (D-r)h(p) を各法線で照合
        assert e>=(D-r)*h(p)-1e-12,(a,e,r)
        if e<mn: mn=e;arg=(a,r)
    print(f"d={d} D={D} p={p} seed={seed} |V|<= {R}")
    print(f"  Δ={Delta:.6f}  D·g(p)={D*g(p):.6f}  b·d={B*d:.6f}  Δ<b·d: {Delta<B*d}")
    print(f"  法線の数={len(normals)}  衝突差の階数の分布={dict(sorted(hist.items()))}  最大階数 r={maxr} (紙の主張 r<=d-1={d-1})")
    print(f"  全方向の最小射影エントロピー={mn:.6f} (a={arg[0]}, r={arg[1]})  紙の下界 (D-d+1)h(p)={(D-d+1)*h(p):.6f}  H(X)={ent(X.values()):.6f}")
    if d==3: print(f"  像が同じ方向になる衝突差の最大個数={par}（1 なら直線型の方向は平面型に支配される）")
    sys.stdout.flush()
if __name__=="__main__":
    run(2,4,0.05,7); run(2,4,0.1,7); run(2,6,0.05,7)
    run(3,6,0.05,11); run(3,6,0.1,11); run(3,6,0.05,12)
    run(3,7,0.05,11)
