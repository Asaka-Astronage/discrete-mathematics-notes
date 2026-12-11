"""SAT search over 22 occupied low-digit classes in the seven-slope layer construction."""
from itertools import product,combinations
from pathlib import Path
import subprocess,json,sys,random
def run(first,number,seconds):
    cells=list(product(range(5),repeat=2));left=set(combinations(cells,3));cases=[]
    while left:
        rep=min(left);cases.append(rep)
        for a,b in cells:
            for u in range(1,5):
                for s in (-1,1):
                    left.discard(tuple(sorted(((a+u*x)%5,(b+s*u*y)%5) for x,y in rep)))
    rng=random.Random(25);rng.shuffle(cases)
    print('orbit cases',len(cases),flush=True)
    for ex in cases[first:first+number]:
        low=sorted(set(cells)-set(ex));points=[(x,y) for x,y in product(range(25),repeat=2) if (x%5,y%5) in low]
        bylow={l:[i+1 for i,(x,y) in enumerate(points) if (x%5,y%5)==l] for l in low}
        clauses=list(bylow.values())+[[bylow[low[0]][0]]]
        for i,(x,y) in enumerate(points):
            for j in range(i):
                a,b=points[j]
                if x==a or any((y-b-s*(x-a))%25==0 for s in range(-3,4)):clauses.append([-i-1,-j-1])
        data=f'p cnf {len(points)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
        res=subprocess.run(['kissat','-q',f'--time={seconds}'],input=data,text=True,capture_output=True)
        print(ex,res.returncode,flush=True)
        if res.returncode not in (10, 20):
            raise RuntimeError(f"Inconclusive SAT result for {ex}: exit {res.returncode}")
        if res.returncode==10:
            take={int(v)-1 for l in res.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
            Path('witnesses/lift25.json').write_text(json.dumps([(x,t,(2*t+b)%25) for i,(x,b) in enumerate(points) if i in take for t in range(25)])+'\n')
            raise RuntimeError("SAT counterexample saved to witnesses/lift25.json")
if __name__=='__main__':run(*map(int,sys.argv[1:]))
