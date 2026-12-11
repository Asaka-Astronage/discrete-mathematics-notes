"""Independent checks of the side-17 plane facts and the 277-point witness.

(1) valid slopes: (a,b) such that the plane z=ax+by contains no queen line -> expect 120, 2040 planes,
    and verify each such plane is an independent 289-set by brute physical attack test.
(2) For every valid (a,b) and EVERY 6-subset X of x-levels (12376), compute for each height t!=0
    the set of admissible outsider abscissae x directly: x is admissible iff all 13 blockers of an
    outsider (x, y, ax+by+t) have x-coordinate outside X. Blockers are computed by walking the
    physical line until it hits the plane (no formula t*i/d used). A_t = #admissible x.
    Check max over all of sum_t A_t^2 (claim 18), and also the y-version.
(3) Max overlap of blocker sets for distinct NON-attacking outsiders, all pairs with q=(0,0,1)
    after normalization, but ALSO without normalization for a few slopes (q ranging over all
    heights t and a translate) as a check of the normalization.
(4) Witness maximal17.json: 277 points, independent, maximal (every other point attacks), not a
    subset of any of the 2040 full planes; exact deficit 12.
"""
import itertools as it, json, numpy as np
from pathlib import Path
n=17
DIRS=[v for v in it.product((-1,0,1),repeat=3) if any(v) and next(x for x in v if x)==1]
def attack(p,q):
    d=[(a-b)%n for a,b in zip(p,q)]
    if not any(d):return False
    for v in DIRS:
        for lam in range(1,n):
            if all((lam*vi-di)%n==0 for vi,di in zip(v,d)):return True
    return False
# precompute attack-difference set
ATT=set()
for v in DIRS:
    for lam in range(1,n):ATT.add(tuple((lam*x)%n for x in v))
def att(p,q):return tuple((a-b)%n for a,b in zip(p,q)) in ATT
assert len(ATT)==13*16
valid=[]
for a in range(n):
    for b in range(n):
        # plane contains a queen line iff some direction v has v_z = a v_x + b v_y
        if all((a*v[0]+b*v[1]-v[2])%n for v in DIRS):valid.append((a,b))
print("valid slopes",len(valid),"-> full affine planes",len(valid)*n)
# brute independence of each plane z=ax+by (c=0 suffices by translation)
for a,b in valid:
    P=[(x,y,(a*x+b*y)%n) for x in range(n) for y in range(n)]
    s=set(P)
    for p in P:
        for v in ATT:
            q=tuple((pi+vi)%n for pi,vi in zip(p,v))
            assert q not in s
print("all 120 slope planes independent (physical check)")
def blockers(a,b,q):
    out=[]
    for v in DIRS:
        for lam in range(n):
            p=tuple((qi+lam*vi)%n for qi,vi in zip(q,v))
            if p[2]==(a*p[0]+b*p[1])%n: out.append(p);break
        else: raise Exception("line misses plane")
    return out
# (2) sum A_t^2
best=0;bestY=0
subsets=list(it.combinations(range(n),6))
XM=np.array([sum(1<<i for i in X) for X in subsets],dtype=np.int64)
for a,b in valid:
    # for height t and abscissa x, the set of blocker x-coordinates (independent of y)
    Bx=np.zeros((n,n,n),dtype=bool)  # [t,x,x'] blocker abscissa x' occurs
    By=np.zeros((n,n,n),dtype=bool)
    for t in range(1,n):
        for x in range(n):
            for p in blockers(a,b,(x,0,(a*x+t)%n)):Bx[t,x,p[0]]=True
            for p in blockers(a,b,(0,x,(b*x+t)%n)):By[t,x,p[1]]=True
    bx=np.zeros((n-1,n),dtype=np.int64);by=np.zeros((n-1,n),dtype=np.int64)
    for t in range(1,n):
        for x in range(n):
            bx[t-1,x]=sum(1<<int(j) for j in np.nonzero(Bx[t,x])[0]);by[t-1,x]=sum(1<<int(j) for j in np.nonzero(By[t,x])[0])
    A=((bx[None,:,:]&XM[:,None,None])==0).sum(axis=2)   # (subsets,t)
    B=((by[None,:,:]&XM[:,None,None])==0).sum(axis=2)
    best=max(best,int((A**2).sum(axis=1).max()));bestY=max(bestY,int((B**2).sum(axis=1).max()))
print("max over 120 slopes x 12376 six-subsets of sum_t A_t^2 =",best," (y-version",bestY,")")
# (3) overlaps
mx=0;pairs=0
for a,b in valid:
    q=(0,0,1);U=set(blockers(a,b,q))
    assert len(U)==13
    for x in range(n):
        for y in range(n):
            for t in range(1,n):
                q2=(x,y,(a*x+b*y+t)%n)
                if q2==q or att(q,q2):continue
                pairs+=1
                mx=max(mx,len(U&set(blockers(a,b,q2))))
print("max common blockers, normalized q=(0,0,1), over",pairs,"compatible pairs:",mx)
# unnormalized spot check on 6 slopes with q at every height and a translate
mx2=0
for a,b in valid[::40]:
    for t0 in (1,2,7,16):
        q=(3,5,(3*a+5*b+t0)%n);U=set(blockers(a,b,q))
        for x in range(n):
            for y in range(n):
                for t in range(1,n):
                    q2=(x,y,(a*x+b*y+t)%n)
                    if q2==q or att(q,q2):continue
                    mx2=max(mx2,len(U&set(blockers(a,b,q2))))
print("unnormalized spot check (3 slopes, heights 1,2,7,16, translated q) max common blockers:",mx2)
# Cauchy-Schwarz arithmetic
print("169s/(4s+9) >= s+12 for s=1..18:",all(169*s>=(s+12)*(4*s+9) for s in range(1,19)),
      " identity check:",all(169*s-(s+12)*(4*s+9)==4*(s-1)*(27-s) for s in range(0,40)))
# (4) witness
W=[tuple(p) for p in json.loads((Path(__file__).resolve().parents[1] / 'witnesses/maximal17.json').read_text())]
S=set(W);assert len(S)==len(W)==277
assert all(0<=c<n for p in W for c in p)
indep=not any(att(p,q) for p,q in it.combinations(W,2))
nonmax=[p for p in it.product(range(n),repeat=3) if p not in S and not any(att(p,q) for q in W)]
inplane=max(sum(1 for (x,y,z) in W if z==(a*x+b*y+c)%n) for a,b in valid for c in range(n))
# line coverage: deficit per direction
lines_missing=[]
for v in DIRS:
    k=v.index(1)
    labs={tuple((p[i]-v[i]*p[k])%n for i in range(3) if i!=k) for p in W}
    lines_missing.append(289-len(labs))
print("witness: size",len(W),"independent",indep,"addable points",len(nonmax),
      "max points on any full affine plane",inplane,"missing lines per direction",set(lines_missing))
