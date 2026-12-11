"""Search an optimal order-10 placement using eight order-five parity classes."""
from itertools import product
from pathlib import Path
from collections import Counter
import json,random
def run():
    pts=list(product(range(5),repeat=3))
    def ok(p,q):
        lengths={min((a-b)%5,(b-a)%5) for a,b in zip(p,q)}
        return 1 in lengths and 2 in lengths
    edges=[sum(1<<i for i,q in enumerate(pts) if ok(p,q)) for p in pts]
    best=[]
    def dfs(p,mask):
        if len(p)==7:
            best.append(tuple(p));return
        while mask.bit_count()>=7-len(p):
            b=mask&-mask;mask^=b;j=b.bit_length()-1
            dfs(p+[j],mask&edges[j])
    dfs([], (1<<125)-1)
    # Build blocked-configuration masks through byte arrays to avoid quadratic bigint updates.
    size=(len(best)+7)//8
    occur=[bytearray(size) for _ in pts]
    for i,p in enumerate(best):
        for q in p:occur[q][i//8]|=1<<(i%8)
    occur=list(map(lambda b:int.from_bytes(b,'little'),occur))
    parity=list(product(range(2),repeat=3))
    full=(1<<len(best))-1
    rel={}
    for gap in parity[1:]:
        for j,p in enumerate(pts):
            bad=0
            for k,q in enumerate(pts):
                diff=[(x-y)%5 for x,y in zip(p,q)]
                if any(t and not g for t,g in zip(diff,gap)):continue
                active={min(t,-t%5) for t,g in zip(diff,gap) if g}
                if len(active)==1:bad|=occur[k]
            rel[gap,j]=bad
    def search(assigned,dom):
        if not dom:return assigned
        b=min(dom,key=lambda j:dom[j].bit_count());bits=dom[b]
        rest={k:s for k,s in dom.items() if k!=b}
        while bits:
            bit=bits&-bits;bits^=bit;i=bit.bit_length()-1
            new={}
            for c,M in rest.items():
                g=parity[b^c];N=M
                for q in best[i]:
                    N &= ~rel[g,q]
                    if not N:break
                if not N:break
                new[c]=N
            else:
                ans=search(assigned|{b:i},new)
                if ans:return ans
    # Normalize the first pattern by all shift, sign, permutation and unit symmetries.
    from itertools import permutations
    left=set(best);roots=[]
    while left:
        p=min(left);roots.append(p)
        shape=[pts[i] for i in p]
        for perm in permutations(range(3)):
            for signs in product((-1,1),repeat=3):
                for u in (1,2):
                    image=[tuple((u*s*q[j])%5 for s,j in zip(signs,perm)) for q in shape]
                    for tr in pts:
                        left.discard(tuple(sorted((5*((a+x)%5)+(b+y)%5)*5+(c+z)%5 for a,b,c in image for x,y,z in [tr])))
    print('first parity orbits',len(roots),flush=True)
    loc={p:i for i,p in enumerate(best)}
    for p in roots:
        found=search({},{0:1<<loc[p],**{j:full for j in range(1,8)}})
        if found:
            placement=[tuple(t+5*((g-t)%2) for t,g in zip(pts[q],parity[b])) for b,i in found.items() for q in best[i]]
            Path('witnesses/small_10.json').write_text(json.dumps(placement)+'\n')
            print('FOUND',len(placement),flush=True);return
    print('UNSAT at 56',flush=True)
if __name__=='__main__':run()
