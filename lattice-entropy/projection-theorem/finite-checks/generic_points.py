# 総称な N 点（d=3、乱数整数）で全ての「平面型」法線（差2本の外積）の最小射影が log N − (3/N)log 3 か（数値）
import random, math
from math import log
def ent(ps): return -sum(q*log(q) for q in ps if q>0)
rnd=random.Random(5)
for N in [6,10,14]:
    P=[tuple(rnd.randint(-10**6,10**6) for _ in range(3)) for _ in range(N)]
    D=[tuple(a-b for a,b in zip(P[j],P[i])) for i in range(N) for j in range(i+1,N)]
    best=log(N)
    for i in range(len(D)):
        x=D[i]
        for j in range(i+1,len(D)):
            y=D[j]; a=(x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
            if not any(a): continue
            c={}
            for p in P: v=sum(s*t for s,t in zip(a,p)); c[v]=c.get(v,0)+1/N
            best=min(best,ent(c.values()))
    print(f"N={N}: 最小射影={best:.6f}  log N−(3/N)log3={log(N)-3/N*log(3):.6f}")
