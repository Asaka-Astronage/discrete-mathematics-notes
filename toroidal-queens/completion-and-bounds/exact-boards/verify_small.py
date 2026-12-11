"""Independent SAT upper certificates via eight parity classes, or maximum planar occupancy."""
from itertools import combinations,product,permutations
from pathlib import Path
import math,subprocess,sys,time
def clauses_for(n):
    points=list(product(range(n),repeat=3))
    ids={p:i+1 for i,p in enumerate(points)}
    clauses=set()
    for p in points:
        for v in product((-1,0,1),repeat=3):
            if not any(v):continue
            for t in range(1,n):
                q=tuple((a+t*b)%n for a,b in zip(p,v))
                clauses.add(tuple(sorted((-ids[p],-ids[q]))))
    return points,ids,list(clauses)
def sat(base,clauses,nvars):
    lines=['p cnf %d %d'%(nvars,len(base)+len(clauses))]
    lines+=[' '.join(map(str,row))+' 0' for row in base+clauses]
    run=subprocess.run(['cadical','-q'],input='\n'.join(lines)+'\n',text=True,capture_output=True)
    assert run.returncode in (10,20),run
    return run.returncode==10
def order8(target):
    grid,ids,base=clauses_for(8)
    def key(p):
        return min(tuple(x%4 for x in p),tuple((x+2)%4 for x in p))
    groups={}
    for p in grid:groups.setdefault(key(p),[]).append(ids[p])
    keys=set(groups)
    missing=set(combinations(sorted(keys),32-target))
    orbits=[]
    while missing:
        rep=min(missing)
        orbits.append(rep)
        for perm in permutations(range(3)):
            for sign in product((-1,1),repeat=3):
                shape=[tuple(s*p[i] for s,i in zip(sign,perm)) for p in rep]
                for tr in keys:
                    missing.discard(tuple(sorted(key([x+a for x,a in zip(p,tr)]) for p in shape)))
    print("n=8 target",target,"missing-class orbit cases",len(orbits),flush=True)
    for j,exc in enumerate(orbits):
        assert not sat(base,[[groups[min(keys-set(exc))][0]],*[groups[k] for k in keys-set(exc)]],512),(j,exc)
    print("independent UNSAT",target,flush=True)
def at_least(lits,k,start):
    # Unary threshold gates. An asserted output forces at least k inputs.
    prev=[];clauses=[]
    for x in lits:
        cur=list(range(start,start+min(k,len(prev)+1)))
        start+=len(cur)
        for i,z in enumerate(cur):
            if i>=len(prev):clauses.append([-z,x])
            else:clauses.append([-z,prev[i],x])
            if i:clauses.append([-z,prev[i-1]])
        prev=cur
    return start,clauses+[[prev[k-1]]]
def order7():
    n=7
    grid,ids,base=clauses_for(n)
    forbidden={tuple(sorted((-a,-b))) for a,b in base}
    plane=[p for p in grid if p[0]==0]
    patterns=[frozenset()]
    for p in plane:
        patterns+= [a|{p} for a in patterns if all(tuple(sorted((ids[q],ids[p]))) not in forbidden for q in a)]
    print("n=7 planar levels",[sum(len(s)==k for s in patterns) for k in range(8)],flush=True)
    remaining={s for s in patterns if len(s)>=3}
    roots=[]
    while remaining:
        p=min(remaining,key=lambda s:(len(s),sorted(s)))
        roots.append(p)
        for u,s,swap in product(range(1,7),(-1,1),(False,True)):
            shape=[(u*y,s*u*z) if not swap else (s*u*z,u*y) for _,y,z in p]
            for a,b in product(range(7),repeat=2):
                remaining.discard(frozenset((0,(y+a)%7,(z+b)%7) for y,z in shape))
    print("max-slice cases",len(roots),flush=True)
    for p in roots:
        occupied={ids[q] for q in p}
        banned={x for x,y in forbidden if y in occupied}|{y for x,y in forbidden if x in occupied}
        candidates=[q for q in grid if q[0] and ids[q] not in banned]
        extra=[[i] for i in occupied]
        v=344
        # At most size(p) in each slice via a threshold on negations.
        for x in range(1,7):
            lits=[-ids[q] for q in candidates if q[0]==x]
            if len(lits)>len(p):
                v,part=at_least(lits,len(lits)-len(p),v);extra+=part
        if len(candidates)<20-len(p):continue
        v,part=at_least([ids[q] for q in candidates],20-len(p),v)
        assert not sat(base,extra+part,v-1),(len(p),p)
        print("UNSAT anchor",sorted(p),flush=True)
    print("independent UNSAT 20")
if __name__=='__main__':
    if sys.argv[1]=='7':order7()
    else:order8(int(sys.argv[2]))
