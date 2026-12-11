"""Audit saved placements, phantoms, trades, and the finite overlap bound independently."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json

def dirs(d):
    return [v for v in product((-1,0,1),repeat=d) if next((s for s in v if s),0)==1]
def safe(n,p,q):
    return len({min((x-y)%n,(y-x)%n) for x,y in zip(p,q)}-{0})>=2
def label(n,p,v):
    k=next(i for i,a in enumerate(v) if a)
    return tuple((x-v[i]*p[k])%n for i,x in enumerate(p) if i!=k)
def verify(n,points):
    points=list(map(tuple,points)); d=len(points[0]);D=dirs(d)
    assert len(set(points))==len(points) and all(len(p)==d and all(0<=x<n for x in p) for p in points)
    assert all(safe(n,p,q) for p,q in combinations(points,2))
    assert all(len({label(n,p,v) for p in points})==len(points) for v in D)
def phantom(n,h,obj):
    used=[]
    assert set(tuple(v) for v,B in obj)==set(dirs(3)) and len(obj)==13
    for v,B in obj:
        lines=[{tuple((a+t*b)%n for a,b in zip(p,v)) for t in range(n)} for p in B]
        assert len(lines)==h and len(set.union(*lines))==n*h
        used.append((tuple(v),lines))
    for (v,A),(w,B) in combinations(used,2):
        span={tuple((s*a+t*b)%n for a,b in zip(v,w)) for s,t in product(range(n),repeat=2)}
        def coset(line):
            p=min(line)
            return min(tuple((a+b)%n for a,b in zip(p,u)) for u in span)
        assert Counter(map(coset,A))==Counter(map(coset,B))
    assert not set.intersection(*(set.union(*ls) for v,ls in used))
def overlap(n):
    grid=list(product(range(n),repeat=3))
    seed=(0,0,1);D=dirs(3)
    deltas={tuple((s*t)%n for s in v) for v in D for t in range(1,n)}
    def neighborhood(p):
        return {tuple((x+u)%n for x,u in zip(p,d)) for d in deltas}
    around=neighborhood(seed)
    planes=[]
    for a,b in product(range(n),repeat=2):
        if (a,b)==(0,0):continue
        f={(x,y,(a*x+b*y)%n) for x,y in product(range(n),repeat=2)}
        if f&deltas:continue
        A=f&around
        assert len(A)==13
        counts=Counter(q for w in A for q in neighborhood(w) if q not in f and q!=seed and q not in around)
        assert max(counts.values())==4
        planes.extend([frozenset((x,y,(z+c)%n) for x,y,z in f) for c in range(n)])
    # Group all graph planes by slope. The distance follows from intersections over the field.
    r=len(planes[0])-max(len(planes[0]&f) for f in planes[1:])
    assert r==n*n-n
    print('overlap <= 4 for every slope;',n,'graph planes',len(planes),'one-sided minimum distance',r)
def main():
    root=Path('witnesses')
    for file in sorted(root.glob('*.json')):
        stem=file.stem;data=json.loads(file.read_text())
        if stem.startswith('phantom'):
            _,n,h=stem.split('_');phantom(int(n),int(h),data)
            print(stem,'pairwise consistent, no candidate');continue
        if stem.startswith(('packing','maximal','slices')):n=int(stem.split('_')[1])
        elif stem.startswith('small_'):n=int(stem.split('_')[1])
        elif stem.startswith(('five','fourdim')):n=5
        else:n=25
        verify(n,data)
        if stem.startswith('maximal'):
            pset=set(map(tuple,data))
            assert all(any(not safe(n,q,p) for p in pset) for q in set(product(range(n),repeat=3))-pset)
        print(stem,'verified',len(data),flush=True)
    for n in [11,13]:overlap(n)
if __name__=='__main__':main()
