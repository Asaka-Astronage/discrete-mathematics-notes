"""Search an optimal order-10 placement using eight order-five parity classes."""
from itertools import product
from pathlib import Path
from collections import Counter
import json,random
def run(target):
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
    forbidden={}
    for b in range(8):
        for c in range(8):
            if b==c:continue
            for j,p in enumerate(pts):
                mask=0;gap=parity[b^c]
                for k,q in enumerate(pts):
                    ds=[(x-y)%5 for x,y in zip(p,q)]
                    if all(not t or g for t,g in zip(ds,gap)) and len({min(t,-t%5) for t,g in zip(ds,gap) if g})==1:mask|=1<<k
                forbidden[b,c,j]=mask
    def shapes(mask,k):
        if not k:yield ();return
        while mask.bit_count()>=k:
            b=mask&-mask;mask^=b;j=b.bit_length()-1
            for t in shapes(mask&edges[j],k-1):yield (j,)+t
    def solve(dom,extras,assigned):
        if dom:
            b=min(dom,key=lambda j:dom[j].bit_count());bits=dom[b]
            while bits:
                bit=bits&-bits;bits^=bit;i=bit.bit_length()-1
                new={};extra={}
                for c,N in dom.items():
                    if c==b:continue
                    for j in best[i]:N &= ~rel[parity[b^c],j]
                    if not N:break
                    new[c]=N
                else:
                    for c,(N,k) in extras.items():
                        for j in best[i]:N &= ~forbidden[b,c,j]
                        if N.bit_count()<k:break
                        extra[c]=(N,k)
                    else:
                        found=solve(new,extra,assigned|{b:best[i]})
                        if found:return found
        elif extras:
            b=min(extras,key=lambda j:extras[j][0].bit_count()-extras[j][1])
            for row in shapes(*extras[b]):
                new={}
                for c,(N,k) in extras.items():
                    if c==b:continue
                    for j in row:N &= ~forbidden[b,c,j]
                    if N.bit_count()<k:break
                    new[c]=(N,k)
                else:
                    f=solve({},new,assigned|{b:row})
                    if f:return f
        else:return assigned
    def profiles(r,length):
        if length==1:yield (r,);return
        for i in range(r+1):
            for tail in profiles(r-i,length-1):yield (i,)+tail
    for p in roots:
        for costs in profiles(56-target,7):
            ds=(0,)+costs
            dom={b:(1<<loc[p] if b==0 else full) for b in range(8) if ds[b]==0}
            extra={b:((1<<125)-1,7-ds[b]) for b in range(8) if ds[b]}
            f=solve(dom,extra,{})
            if f:
                placement=[tuple(t+5*((g-t)%2) for t,g in zip(pts[q],parity[b])) for b,row in f.items() for q in row]
                Path(f'witnesses/small_10_{target}.json').write_text(json.dumps(placement)+'\n')
                print('FOUND',len(placement),flush=True);return
        print('finished first pattern',p,flush=True)
    print('UNSAT',target,flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]))
