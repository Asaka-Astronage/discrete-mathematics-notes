# Independent enumeration of all exceptional projection directions in the plane.
import itertools, math, random
from math import gcd, log
def ent(ps): return -sum(p*log(p) for p in ps if p>0)
def h(p): return ent([p,1-p])
def g(p): return ent([(1-p)**2,2*p*(1-p),p*p])-h(p)
random.seed(7); d=2
for D,p in [(4,0.05),(4,0.1),(6,0.05)]:
    while True:
        V=[(random.randint(-10**6,10**6),random.randint(-10**6,10**6)) for _ in range(D)]
        vecs=[c for c in itertools.product(range(-2,3),repeat=D) if any(c)]
        img=[ (sum(ci*v[0] for ci,v in zip(c,V)), sum(ci*v[1] for ci,v in zip(c,V))) for c in vecs]
        if any(x==(0,0) for x in img): continue
        # 強い一般位置（d=2）：独立な2本の像が独立。像が平行な2本は元も平行であること
        ok=True; dirs={}
        for c,x in zip(vecs,img):
            gg=gcd(abs(x[0]),abs(x[1])); k=(x[0]//gg,x[1]//gg)
            if k[0]<0 or (k[0]==0 and k[1]<0): k=(-k[0],-k[1])
            dirs.setdefault(k,[]).append(c)
        for k,cs in dirs.items():
            c0=cs[0]
            for c in cs[1:]:
                # c と c0 が平行か（2x2 小行列が全て0）
                if any(c0[i]*c[j]-c0[j]*c[i] for i in range(D) for j in range(D)): ok=False;break
            if not ok: break
        if ok: break
    X={}
    for e in itertools.product([0,1],repeat=D):
        pr=math.prod(p if t else 1-p for t in e)
        x=(sum(t*v[0] for t,v in zip(e,V)),sum(t*v[1] for t,v in zip(e,V))); X[x]=X.get(x,0)+pr
    S={}
    for x,u in X.items():
        for y,w in X.items():
            z=(x[0]+y[0],x[1]+y[1]); S[z]=S.get(z,0)+u*w
    Delta=ent(S.values())-ent(X.values())
    pts=list(X); normals=set()
    for x in pts:
        for y in pts:
            if x<y:
                dx,dy=y[0]-x[0],y[1]-x[1]; a=(dy,-dx); gg=gcd(abs(a[0]),abs(a[1])); a=(a[0]//gg,a[1]//gg)
                if a[0]<0 or (a[0]==0 and a[1]<0): a=(-a[0],-a[1])
                normals.add(a)
    mn=ent(X.values())  # 法線以外の方向は台上単射
    for a in normals:
        q={}
        for x,u in X.items(): s=a[0]*x[0]+a[1]*x[1]; q[s]=q.get(s,0)+u
        mn=min(mn,ent(q.values()))
    print(f"D={D} p={p} Δ={Delta:.5f} D·g={D*g(p):.5f} b·d={d*log(2)/2:.5f} 全方向の最小射影={mn:.5f} 下界(D−d+1)h={(D-d+1)*h(p):.5f} 法線の数={len(normals)}")
