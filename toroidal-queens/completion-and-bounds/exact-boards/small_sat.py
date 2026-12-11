"""Search full occupancy of the 32 order-eight clique classes, or subproblems fixed by symmetry."""
from itertools import product,combinations
from pathlib import Path
from collections import defaultdict
import subprocess, json, sys

def compatible(p,q,n):
    gaps={(a-b)%n for a,b in zip(p,q)}
    return all(not gaps<={0,t,-t%n} for t in gaps if t)

def solve8():
    grid=list(product(range(8),repeat=3))
    ids={p:i+1 for i,p in enumerate(grid)}
    classes=defaultdict(list)
    for p in grid:
        a=tuple(x%4 for x in p)
        key=min(a,tuple((x+2)%4 for x in a))
        classes[key].append(ids[p])
    clauses=[[1],*classes.values()]
    for p,q in combinations(grid,2):
        if not compatible(p,q,8): clauses.append([-ids[p],-ids[q]])
    cnf=Path("logs/order8.cnf")
    cnf.write_text(f"p cnf 512 {len(clauses)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    res=subprocess.run(['kissat','--time=120',str(cnf)],text=True,capture_output=True)
    Path('logs/order8_sat.txt').write_text(res.stdout)
    if res.returncode==10:
        used={int(i) for l in res.stdout.splitlines() if l.startswith('v ') for i in l[2:].split() if int(i)>0}
        Path('witnesses/order8_sat.json').write_text(json.dumps([p for p in grid if ids[p] in used])+'\n')
if __name__=='__main__': solve8()
