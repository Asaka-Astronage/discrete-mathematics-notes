"""Look for a copy of the solved eight-direction quotient inside each cyclic quotient."""
from itertools import product,permutations
from math import gcd
from pathlib import Path
import json
def run():
    n=25;units=[i for i in range(1,n) if i%5]
    remaining={p for p in product(range(n),repeat=3) if {min(x%5,-x%5) for x in p}>={1,2}}
    embeddings=[];other=[]
    while remaining:
        v=min(remaining)
        for p in permutations(v):
            for a in units:
                for s in product((-1,1),repeat=3):remaining.discard(tuple(a*x*t%n for x,t in zip(p,s)))
        k=next(i for i,x in enumerate(v) if x%5)
        def proj(x):return tuple((y-c*x[k]*pow(v[k],-1,n))%n for i,(y,c) in enumerate(zip(x,v)) if i!=k)
        bad={proj(tuple(a*x for x in p)) for a in range(n) for p in product((-1,0,1),repeat=3)}
        prim=[p for p in bad if any(x%5 for x in p)]
        def search():
            for a,b in prim:
                for c,d in prim:
                    if (a*d-b*c)%5==0:continue
                    if all(((a+j*c)%n,(b+j*d)%n) in bad for j in range(-3,4)):return (a,b,c,d)
        mat=search()
        if mat:embeddings.append([v,mat])
        else:other.append(v)
    Path('logs/orbit_embeddings.json').write_text(json.dumps(embeddings)+'\n')
    print('inherited',len(embeddings),'other',other)
if __name__=='__main__':run()
