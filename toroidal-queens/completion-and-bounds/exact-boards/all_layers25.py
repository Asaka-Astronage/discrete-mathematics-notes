"""Exact quotient packing with arbitrary primitive period, using all queen displacements."""
from itertools import product,combinations
from pathlib import Path
import subprocess,sys,json
def search(v,solver,limit):
    n=25;k=next(i for i,c in enumerate(v) if c%5)
    def proj(x):return tuple((a-t*x[k]*pow(v[k],-1,n))%n for j,(a,t) in enumerate(zip(x,v)) if j!=k)
    rows=list(product(range(25),repeat=2));small=list(product(range(5),repeat=2))
    bad={proj(tuple(t*x for x in q)) for t in range(25) for q in product((-1,0,1),repeat=3)}
    assert all((5*a,5*b) in bad for a,b in small)
    edges=[[-i-1,-j-1] for i,(x,y) in enumerate(rows) for j,(a,b) in enumerate(rows[:i]) if ((x-a)%25,(y-b)%25) in bad]
    base=''.join(' '.join(map(str,c))+' 0\n' for c in edges)
    low={p:[i+1 for i,(x,y) in enumerate(rows) if (x%5,y%5)==p] for p in small}
    rest=set(combinations(small,3)); reps=[]
    while rest:
        H=min(rest);reps.append(H)
        for a,b in small:
            for u in range(1,5):
                rest.discard(tuple(sorted(((u*x+a)%5,(u*y+b)%5) for x,y in H)))
    outcomes=[]
    for H in reps:
        take=sorted(set(small)-set(H));cls=[low[y] for y in take]+[[low[take[0]][0]]]
        data=f'p cnf 625 {len(edges)+len(cls)}\n'+base+''.join(' '.join(map(str,c))+' 0\n' for c in cls)
        cmd=[solver,'-q',f'--time={limit}'] if solver=='kissat' else [solver,'-q','-t',str(limit)]
        out=subprocess.run(cmd,input=data,text=True,capture_output=True);outcomes.append(out.returncode)
        if out.returncode not in (10, 20):
            raise RuntimeError(f"Inconclusive SAT result for {v}, {H}: exit {out.returncode}")
        if out.returncode==10:
            chosen={int(t)-1 for l in out.stdout.splitlines() if l.startswith('v ') for t in l[2:].split() if int(t)>0}
            pts=[]
            for i in chosen:
                x=list(rows[i]);x.insert(k,0)
                pts.extend([tuple((a+t*b)%25 for a,b in zip(x,v)) for t in range(25)])
            Path('witnesses/period25_improved.json').write_text(json.dumps(pts)+'\n')
            raise RuntimeError("SAT counterexample saved to witnesses/period25_improved.json")
    print(v, {s:outcomes.count(s) for s in set(outcomes)},flush=True)
if __name__=='__main__':
    for s in sys.argv[3:]:search(tuple(map(int,s.split(','))),sys.argv[1],int(sys.argv[2]))
