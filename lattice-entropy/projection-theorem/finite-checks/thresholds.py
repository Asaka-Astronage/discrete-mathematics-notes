import math, random, itertools
from math import log, exp
b=log(2)/2
def ent(ps): return -sum(q*log(q) for q in ps if q>0)
def hb(t): return ent([t,1-t])
print("(1) 段2b の t が 2bd·t + h_b(t) <= ε/2 を満たすか（格子で確認）")
worst=0
for d in [1,2,3,5,10,30,100,1000]:
    for eps in [1.0,0.5,0.1,1e-2,1e-3,1e-5,1e-8]:
        L=log(4*math.e*(b*d+1)/eps); t=eps/(4*b*d+4*L)
        r=(2*b*d*t+hb(t))/(eps/2); worst=max(worst,r)
print("   max (2bd t + h_b(t))/(ε/2) =",round(worst,4))
print("(2) 段5：M0=1+5d/ε で d·e_W(M0) <= ε/4、b ρ^2 <= ε/4（ρ=ε^{1/2}/1.18）")
def eW(m):  # Wang の誤差（nats）：ln2·[3log2e/(4(M−1)) + (3/4)log2(1+2^{−(M−1)/2})]、M=m/ln2 ビット
    M=m/log(2); return log(2)*(3*math.log2(math.e)/(4*(M-1))+0.75*math.log2(1+2**(-(M-1)/2)))
worst=0
for d in [1,2,3,5,10,100,1000]:
    for eps in [1.0,0.5,0.1,1e-2,1e-4]:
        M0=1+5*d/eps; worst=max(worst,d*eW(M0)/(eps/4))
print("   max d·e_W(M0)/(ε/4) =",round(worst,4), "  b/1.18^2 =",round(b/1.18**2,4),"(<=1/4 なら可)")
print("(3) 損失式 Δ(X) >= q²Δ(X′) − h_b(q) の乱数検査（Z 上、X=U+Z 型、U と Z は従属可）")
def conv(p,q):
    s={}
    for x,u in p.items():
        for y,w in q.items(): s[x+y]=s.get(x+y,0)+u*w
    return s
def H(p): return ent(p.values())
rnd=random.Random(1); bad=0
for trial in range(300):
    n=rnd.randint(2,8); joint={}
    for _ in range(rnd.randint(3,25)):
        u=rnd.randint(0,30); z=rnd.choice([0,1,2,50,100,137,400][:n]); joint[(u,z)]=joint.get((u,z),0)+rnd.random()
    s=sum(joint.values()); joint={k:v/s for k,v in joint.items()}
    zs=sorted({z for _,z in joint}); A=set(rnd.sample(zs,rnd.randint(1,len(zs))))
    X={};Xp={};q=0
    for (u,z),w in joint.items():
        X[u+z]=X.get(u+z,0)+w
        if z in A: Xp[u+z]=Xp.get(u+z,0)+w; q+=w
    Xp={k:v/q for k,v in Xp.items()}
    D=H(conv(X,X))-H(X); Dp=H(conv(Xp,Xp))-H(Xp)
    if D < q*q*Dp-hb(q)-1e-12: bad+=1
print("   違反数 =",bad,"/300")
print("(4) 一般の位置より強い『総称』な N 点（d=2、乱数整数）：全法線の最小射影 vs log N − (d/N)log d")
def minproj(pts):
    N=len(pts); best=log(N); normals=set()
    for i in range(N):
        for j in range(i+1,N):
            dx,dy=pts[j][0]-pts[i][0],pts[j][1]-pts[i][1]; g=math.gcd(dx,dy); a=(dy//g,-dx//g)
            if a<(0,0): a=(-a[0],-a[1])
            normals.add(a)
    for a in normals:
        c={}
        for x in pts: v=a[0]*x[0]+a[1]*x[1]; c[v]=c.get(v,0)+1/N
        best=min(best,ent(c.values()))
    return best
for N in [4,8,16,64]:
    pts=[(rnd.randint(-10**6,10**6),rnd.randint(-10**6,10**6)) for _ in range(N)]
    X={p:1/N for p in pts}; S={}
    for x in pts:
        for y in pts: z=(x[0]+y[0],x[1]+y[1]); S[z]=S.get(z,0)+1/N/N
    print(f"   N={N}: Δ={ent(S.values())-log(N):.4f} <= log((N+1)/2)={log((N+1)/2):.4f}; 最小射影={minproj(pts):.4f}; log N−(2/N)log2={log(N)-2/N*log(2):.4f}; log(N/2)={log(N/2):.4f}")
print("(5) 総称な点で得る下界 M(d,ε) ≥ log N − (d/N)log d（log((N+1)/2) < db−ε）と Bernoulli 族の比較（ε/d→0）")
for d in [3,4,6,8,10,20,40]:
    N=math.ceil(2*exp(b*d))-2
    while log((N+1)/2)>=b*d: N-=1
    lbP = log(N)-(d/N)*log(d) if N>=d+1 else float('nan')
    print(f"   d={d}: N={N}, 点の下界={lbP:.3f}（=db+log2−o(1)={b*d+log(2):.3f}）, 比較式 db−log d+log2={b*d-log(d)+log(2):.3f}, 0.412d={0.412*d:.3f}")
