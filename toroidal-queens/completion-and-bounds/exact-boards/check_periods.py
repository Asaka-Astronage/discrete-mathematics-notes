"""Audit every period using orbit partitions of the original cube and independent SAT or maps."""
from itertools import product,permutations,combinations
from pathlib import Path
import json,subprocess
def run():
    n=25;grid=list(product(range(n),repeat=3));units=[i for i in range(n) if i%5]
    recorded={tuple(v):mat for v,mat in json.loads(Path('logs/orbit_embeddings.json').read_text())}
    cases=sorted({tuple(map(int,s.split(')')[0].split('(')[1].split(','))) for s in Path('logs/directions25.txt').read_text().splitlines() if '(' in s})
    covered=set()
    for v in cases:
        for q in permutations(v):
            for a in units:
                for s in product((-1,1),repeat=3):covered.add(tuple(x*b*a%n for x,b in zip(q,s)))
    admissible={q for q in grid if {min(x%5,-x%5) for x in q}>={1,2}}
    assert covered==admissible
    attacks={tuple(t*x%n for x in v) for t in range(n) for v in product((-1,0,1),repeat=3)}
    for v in cases:
        pivot=next(i for i,a in enumerate(v) if a%5)
        def inject(pair):
            q=list(pair);q.insert(pivot,0);return tuple(q)
        labels=list(product(range(n),repeat=2));owner={}
        for i,p in enumerate(labels):
            for j in range(n):owner[tuple((x+j*d)%n for x,d in zip(inject(p),v))]=i
        assert len(owner)==n**3
        bad={owner[q] for q in attacks}
        if v in recorded:
            a,b,c,d=recorded[v]
            assert (a*d-b*c)%5
            for x,y in [(0,1)]+[(1,s) for s in range(-3,4)]:
                for j in range(1,25):
                    assert owner[inject(((j*(a*x+c*y))%n,(j*(b*x+d*y))%n))] in bad
            print(v,'eight directions embedded',flush=True);continue
        edges=[]
        low={}
        for i,(x,y) in enumerate(labels):
            low.setdefault((x%5,y%5),[]).append(i+1)
            for j in bad:
                a,b=labels[j];q=((x+a)%25)*25+(y+b)%25
                if q>i:edges.append(f'-{i+1} -{q+1} 0')
        for vs in low.values():
            assert all(owner[inject(tuple((a-b)%25 for a,b in zip(labels[q-1],labels[p-1])))] in bad for p,q in combinations(vs,2))
        # Normalize a hole to zero and take scalar orbits fixing that hole.
        rest=set(combinations(sorted(set(low)-{(0,0)}),2));cnt=0
        while rest:
            h=min(rest);cnt+=1
            for u in (1,2,3,4):rest.discard(tuple(sorted(((u*x)%5,(u*y)%5) for x,y in h)))
            chosen=sorted(set(low)-{(0,0),*h})
            clauses=edges+[' '.join(map(str,low[c]))+' 0' for c in chosen]+[str(low[chosen[-1]][-1])+' 0']
            data=f'p cnf 625 {len(clauses)}\n'+'\n'.join(clauses)+'\n'
            r=subprocess.run(['cadical','-q'],input=data,text=True,capture_output=True)
            assert r.returncode==20,(v,h,r.returncode)
        print(v,cnt,'direct exclusions',flush=True)
    print('all primitive periods verified',flush=True)
if __name__=='__main__':run()
