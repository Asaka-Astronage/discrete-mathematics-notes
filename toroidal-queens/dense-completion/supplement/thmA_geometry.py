"""Independent checks for Theorem A, Section 1-2 geometry (audit, not importing Wave 3 code).

1. 3|n planar obstruction: 2*sum t^2 mod n != 0 iff 3|n (for odd n up to 3000).
2. For every odd n coprime to 6 in a list including composites, and for the coordinate slice z=c
   and the tilted slice x+y=c:
   - physical directions lying in the slice (horizontal) = image of the 4 intrinsic queen directions
   - transverse directions have unit normal component
   - propagation graph on the 9 transverse directions: edge v~v' iff v' lies in span(v,w) for a
     horizontal physical w (computed directly over Z/n, no slope formula), and is connected.
3. Distinct queen lines through a point meet only there (odd n), checked in 3D.
4. h=5,6 propagation survivors computed over Z/n (blocked set D must satisfy: for u in D,
   #{horizontal classes w : exists v notin D with v in span(u,w)} <= h-4).
"""
import itertools as it, sys
from collections import Counter

def dirs3():
    out=[]
    for v in it.product((-1,0,1),repeat=3):
        if any(v) and next(x for x in v if x)==1: out.append(v)
    return out
D3=dirs3(); assert len(D3)==13

def in_span(vp,v,w,n):
    """Is the direction vp (as a vector mod n) in R*v+R*w with nonzero v-coefficient? brute force."""
    for b in range(1,n):
        for a in range(n):
            if all((b*vp[i]-(a*w[i]+v[i]))%n==0 for i in range(3)):
                return True
    return False

def span_contains(vp,v,w,n):
    # vp parallel to some a*w + v ; scale vp by unit/nonunit b: we need vp line inside plane span(v,w)
    # i.e. exists (a,b) with vp = a*w + b*v and b a unit (transverse part). brute force.
    for b in range(n):
        for a in range(n):
            if all((vp[i]-(a*w[i]+b*v[i]))%n==0 for i in range(3)):
                return True
    return False

def check_slices(n):
    res={}
    for name,normal in (("coord z",(0,0,1)),("tilted x+y",(1,1,0))):
        hor=[v for v in D3 if sum(a*b for a,b in zip(v,normal))%n==0]
        tr=[v for v in D3 if v not in hor]
        assert len(hor)==4 and len(tr)==9, (n,name)
        import math
        assert all(math.gcd(sum(a*b for a,b in zip(v,normal))%n,n)==1 for v in tr)
        # intrinsic directions: for tilted, map intrinsic (x,z) dir (p,q) -> (p,-p,q)
        if name.startswith("tilted"):
            intr=[(p,q) for p,q in it.product((-1,0,1),repeat=2) if (p,q)!=(0,0) and next(x for x in (p,q) if x)==1]
            img=sorted(set(tuple(x for x in (p,-p,q)) for p,q in intr))
            assert sorted(hor)==img, (hor,img)
        # propagation edges: v' in span(v,w) for some horizontal w
        E={v:set() for v in tr}
        for v,vp in it.permutations(tr,2):
            for w in hor:
                if span_contains(vp,v,w,n):
                    E[v].add(vp);break
        # symmetric?
        assert all(v in E[vp] for v in tr for vp in E[v])
        seen={tr[0]};st=[tr[0]]
        while st:
            x=st.pop()
            for y in E[x]:
                if y not in seen: seen.add(y);st.append(y)
        res[name]=(len(seen),sum(len(E[v]) for v in tr)//2)
    return res

def lines_meet_only_at_point(n):
    for v,w in it.combinations(D3,2):
        for s in range(1,n):
            for t in range(1,n):
                if all((s*v[i]-t*w[i])%n==0 for i in range(3)): return False
    return True

def survivors(n,h):
    """blocked-set survivors at coordinate slice z=c, computed over Z/n."""
    tr=[(i,j,1) for i in (-1,0,1) for j in (-1,0,1)]
    hor=[(1,0,0),(0,1,0),(1,1,0),(1,-1,0)]
    cls={}
    for u in tr:
        for v in tr:
            if u==v: continue
            for k,w in enumerate(hor):
                if span_contains(v,u,w,n): cls[(u,v)]=k
    hist=Counter()
    for r in range(1,10):
        for Dset in it.combinations(tr,r):
            ok=True
            for u in Dset:
                ws={cls[(u,v)] for v in tr if v not in Dset and (u,v) in cls}
                if len(ws)>h-4: ok=False;break
            if ok: hist[r]+=1
    return dict(sorted(hist.items()))

if __name__=="__main__":
    bad=[n for n in range(3,3001,2) if ((n*(n-1)*(2*n-1)//3)%n==0) != (n%3!=0)]
    print("3|n obstruction: 2*sum t^2 == 0 mod n exactly when 3 does not divide n, odd n<=3000; exceptions:",bad)
    for n in (9,15,21,27,45,81,135):
        print("  n=%d 2*sum t^2 mod n = %d"%(n,(n*(n-1)*(2*n-1)//3)%n))
    ns=[5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,55,65,77,85,91,95,119,121,125]
    for n in ns:
        r=check_slices(n)
        print("n=%3d"%n,"propagation (reached,edges):",r,"lines meet only at point:",lines_meet_only_at_point(n) if n<=55 else "skipped")
    for n in (5,7,11,25,35,49):
        print("n=%d survivors h=5:"%n,survivors(n,5)," h=6:",survivors(n,6))
