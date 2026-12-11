"""Exact layered decision search. Canonicalize a largest first slice using torus symmetries."""
from itertools import combinations,product
from functools import lru_cache
from math import gcd
from pathlib import Path
import sys,json,time
def solve(n,target):
    cells=range(n*n)
    coords=[divmod(j,n) for j in cells]
    pair=lambda p,q: len({min((a-b)%n,(b-a)%n) for a,b in zip(p,q)}-{0})>=2
    levels=[[()]]
    for k in range(1,n+1):
        levels.append([p+(v,) for p in levels[-1] for v in range(p[-1]+1 if p else 0,n*n) if all(pair(coords[v],coords[u]) for u in p)])
    print("planar levels",list(map(len,levels)),flush=True)
    def norm(p):
        best=None
        for o in p:
            points=[tuple((x-y)%n for x,y in zip(coords[v],coords[o])) for v in p]
            for unit in range(1,n):
                if gcd(unit,n)>1:continue
                for s in (-1,1):
                    for flip in (0,1):
                        row=tuple(sorted((a*unit%n)*n+(s*b*unit%n) if not flip else (s*b*unit%n)*n+(a*unit%n) for a,b in points))
                        if best is None or row<best:best=row
        return best
    allrows=[p for group in levels for p in group]
    index={p:i for i,p in enumerate(allrows)}
    ends=[];total=0
    for g in levels:
        total+=len(g);ends.append(total)
    allbits=(1<<len(allrows))-1
    bits=[0]*(n*n)
    for i,p in enumerate(allrows):
        for v in p:bits[v]|=1<<i
    masks=[[0]*(n*n) for _ in range(n)]
    for gap in range(1,n):
        for v,(a,b) in enumerate(coords):
            mask=0
            for i,j in product((-gap,0,gap),repeat=2):
                mask |= bits[((a+i)%n)*n+(b+j)%n]
            masks[gap][v]=mask
    @lru_cache(None)
    def allowed(row,gap):
        bad=0
        for v in allrows[row]:bad|=masks[gap][v]
        return allbits^bad
    size=[len(p) for p in allrows]
    def visit(domains,goal,chosen):
        if not domains:return chosen if goal<=0 else None
        caps=[size[b.bit_length()-1] for x,b in domains]
        slack=sum(caps)-goal
        if slack<0:return
        # Select the slice with fewest options that retain enough total capacity.
        small=[]
        for (x,b),cap in zip(domains,caps):
            m=cap-slack
            if m>0:b &= ~((1<<ends[m-1])-1)
            small.append((b.bit_count(),x,b))
        _,x,opts=min(small)
        while opts:
            i=opts.bit_length()-1
            opts^=1<<i
            tail=[(y,b & allowed(i,(x-y)%n)) for y,b in domains if y!=x]
            ans=visit(tail,goal-size[i],chosen+[(x,i)])
            if ans is not None:return ans
    for k in reversed(range((target+n-1)//n,n+1)):
        roots=sorted({norm(p) for p in levels[k] if 0 in p})
        capmask=(1<<ends[k])-1
        print("target",target,"largest",k,"roots",len(roots),flush=True)
        for root in roots:
            i=index[root]
            ans=visit([(x,capmask & allowed(i,x)) for x in range(1,n)],target-k,[(0,i)])
            if ans is not None:
                points=[(x,*coords[v]) for x,j in ans for v in allrows[j]]
                Path(f'witnesses/slices_{n}_{target}.json').write_text(json.dumps(points)+'\n')
                print("SAT",len(points),flush=True)
                return
    print("UNSAT",target,flush=True)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
