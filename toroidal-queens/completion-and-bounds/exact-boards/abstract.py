"""Enumerate abstract simple hole families by matching quotient-plane histograms, at prime sides."""
from itertools import product,combinations
from functools import lru_cache
import sys
def run(n,h,first=False):
    directions=[v for v in product((0,1,-1),repeat=3) if next((x for x in v if x),0)==1]
    # Start with coordinate directions so early consistency sees all three 1D coordinates.
    directions.sort(key=lambda v:sum(bool(x) for x in v))
    grid=list(product(range(n),repeat=3))
    planes={}
    for v in directions:
        i=next(i for i,a in enumerate(v) if a)
        def label(p):return tuple((a-b*p[i])%n for j,(a,b) in enumerate(zip(p,v)) if i!=j)
        lines={}
        for p in grid:lines.setdefault(label(p),[]).append(p)
        planes[v]=[line for _,line in sorted(lines.items())]
    def normal(v,w):
        a=[(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3])%n for i in range(3)]
        c=pow(next(x for x in a if x),-1,n)
        return tuple(x*c%n for x in a)
    spaces=[sorted({normal(v,w) for w in directions if w!=v}) for v in directions]
    options=list(combinations(range(n*n),h))
    @lru_cache(None)
    def index(i):
        out={}
        for u in spaces[i]:
            vals=[sum(a*b for a,b in zip(line[0],u))%n for line in planes[directions[i]]]
            bins={}
            for j,s in enumerate(options):
                val=tuple(sorted(vals[k] for k in s))
                bins[val]=bins.get(val,0)|(1<<j)
            out[u]=bins
        return out
    allowed=[(1<<len(options))-1]*13
    for i in range(13):index(i)
    total=lifted=0
    def visit(ids,domains,used):
        nonlocal total,lifted
        if not domains:
            total+=1
            candidates=set(grid)
            for i,opt in ids.items():
                candidates.intersection_update(p for k in options[opt] for p in planes[directions[i]][k])
            if any(all(len({j for p in subset for j,line in enumerate(planes[v]) if p in line})==h for v in directions)
                   for subset in combinations(candidates,h)):
                lifted+=1
            return False if not first else total>lifted
        i=min(domains,key=lambda j:domains[j].bit_count())
        bits=domains[i]
        while bits:
            b=bits&-bits;bits^=b
            opt=b.bit_length()-1
            more=domains.copy();del more[i]
            observed={}
            for u,blocks in index(i).items():
                if u in used:continue
                key=next(k for k,mask in blocks.items() if mask&b)
                observed[u]=key
                for j in more:
                    if u in index(j):more[j]&=index(j)[u].get(key,0)
            if all(more.values()) and visit(ids|{i:opt},more,used|observed):return True
    visit({},dict(enumerate(allowed)),{})
    print(n,h,total,lifted,'first obstruction mode' if first else 'exhaustive',flush=True)
if __name__=='__main__':
    for h in map(int,sys.argv[2:]):run(int(sys.argv[1]),h)
