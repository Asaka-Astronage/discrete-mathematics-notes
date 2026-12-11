"""Exact improvement question after freezing part of an incumbent."""
import itertools as it
import json,random,subprocess,tempfile
from collections import defaultdict
from pathlib import Path
WITNESSES = Path(__file__).resolve().parents[2] / 'witnesses'
base = set(map(tuple, json.loads((WITNESSES / 'packing_25_0_1_2.json').read_text())))
rng=random.Random(50125)
scopes=[]
def orbit(p,v):
    return tuple(sorted(tuple((x+t*y)%25 for x,y in zip(p,v)) for t in range(5))) if any(v) else (p,)
def totalizer(xs,clauses,nxt):
    if len(xs)<=1:return xs
    split=len(xs)//2
    a=totalizer(xs[:split],clauses,nxt);b=totalizer(xs[split:],clauses,nxt)
    c=[next(nxt) for _ in xs]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if i+j<len(c):clauses.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-c[i+j]])
    return c
def trial(universe,labels,initial,free,kind,orbit_size):
    fixed=initial-free
    scopes.append(dict(name=kind,period=([0,5,10] if kind.startswith("A-") else [5,5,10]) if orbit_size==5 else [0,0,0],fixed=[p[0] for p in sorted(fixed)]))
    used={v for p in fixed for v in labels[p]}
    allowed=[p for p in universe if not (used & labels[p])]
    ids={p:i+1 for i,p in enumerate(allowed)}
    groups=defaultdict(list)
    for p,i in ids.items():
        for key in labels[p]:groups[key].append(i)
    clauses=[[-a,-b] for group in groups.values() for a,b in it.combinations(group,2)]
    slots=defaultdict(list)
    for p,i in ids.items():
        slot=tuple(x%5 for x in p[0]) if orbit_size==5 else p[0][:2]
        slots[slot].append(i)
    nxt=it.count(len(ids)+1);occupied=[]
    for vs in slots.values():
        if len(vs)==1:occupied+=vs
        else:
            u=next(nxt);occupied.append(u);clauses.append([-u]+vs)
    goal=len(free)+1
    if len(occupied)>=goal:clauses.append([totalizer(occupied,clauses,nxt)[goal-1]])
    else:clauses.append([])
    cnf=f'p cnf {next(nxt)-1} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    result=subprocess.run(['kissat','-q','--time=4'],input=cnf,text=True,capture_output=True)
    print(kind,len(fixed),len(free),len(allowed),len(slots),result.returncode,flush=True)
    if result.returncode != 20:
        raise RuntimeError(f"{kind}: expected UNSAT (20), got {result.returncode}")
def run(v,inc):
    univ=sorted({orbit(p,v) for p in it.product(range(25),repeat=3)})
    initial=set(orbit(p,v) for p in inc);size=len(univ[0])
    dirs=[d for d in it.product((-1,0,1),repeat=3) if next((x for x in d if x),0)==1]
    def label(q,d):
        j=d.index(1)
        return tuple((q[k]-q[j]*d[k])%25 for k in range(3) if k!=j)
    labels={p:{(d,*min(label(q,d) for q in p)) for d in dirs} for p in univ}
    if size==5:
        tag='A' if v[0]==0 else 'B'
        for k in (10,20,30):
            for j in range(6):
                trial(univ,labels,initial,set(rng.sample(sorted(initial),k)),f'{tag}-random{k}-{j}',size)
        for j in range(6):
            low=j%5
            free={p for p in initial if p[0][j//5]%5==low}
            trial(univ,labels,initial,free,f'{tag}-residue{j}',size)
    else:
        for k in (3,4,5):
            for t in (0,3,11,19):
                free={p for p in initial if (p[0][0]-t)%25<k}
                trial(univ,labels,initial,free,f'layers{k}-{t}',size)
        for x,y in [(0,0),(3,4),(11,10),(19,20)]:
            free={p for p in initial if (p[0][0]-x)%25<5 and (p[0][1]-y)%25<5}
            trial(univ,labels,initial,free,f'block{x}-{y}',size)
if __name__=='__main__':
    print('trial fixed freed candidates slots kissat_exit',flush=True)
    run((0,5,10),base)
    run((5,5,10),set(map(tuple,json.loads((WITNESSES / 'orbitB.json').read_text()))))
    run((0,0,0),base)
    Path("logs").mkdir(exist_ok=True)
    Path("logs/repair_scopes.json").write_text(json.dumps(scopes,separators=(",",":"))+"\n")
