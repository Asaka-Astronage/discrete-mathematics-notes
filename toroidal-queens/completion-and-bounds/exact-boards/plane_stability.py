"""Compute pairwise blocker intersections and create the first maximal obstruction."""
from itertools import product
from pathlib import Path
import json
def run(n):
    grid=list(product(range(n),repeat=3))
    zero=(0,0,0)
    ds=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]
    moves={tuple(t*a%n for a in v) for v in ds for t in range(1,n)}
    origin=(0,0,1);maxima={};examples=[]
    for a,b in product(range(n),repeat=2):
        def height(x):return (x[2]-a*x[0]-b*x[1])%n
        if any(height(v)==0 for v in ds):continue
        inv=[pow(height(v),-1,n) for v in ds]
        def blockers(x):
            s=height(x)
            return {tuple((c-s*t*w)%n for c,w in zip(x,v)) for v,t in zip(ds,inv)}
        h=blockers(origin)
        overlap=max(len(h&blockers(q)) for q in grid if height(q) and q!=origin and tuple((x-y)%n for x,y in zip(q,origin)) not in moves)
        maxima[overlap]=maxima.get(overlap,0)+1
        if not examples:
            examples=[p for p in grid if not height(p) and p not in h]+[origin]
            Path(f'witnesses/maximal_{n}.json').write_text(json.dumps(examples)+'\n')
    print(n,'slopes by maximum blocker overlap',maxima,'surgery size',len(examples),flush=True)
if __name__=='__main__':
    for n in (11,13):run(n)
