"""Generate conflict graphs on translation orbits, search them, and expand witnesses."""
from itertools import product
from pathlib import Path
import json, subprocess, argparse, math

def graph(n,step):
    points=list(product(range(n),repeat=3))
    attack={tuple(t*u%n for u in v) for v in product((-1,0,1),repeat=3) for t in range(n)}
    zero=(0,0,0)
    subgroup={tuple(t*a%n for a in step) for t in range(n)}
    if (subgroup & attack)!={zero}:
        return
    identify={}
    orbits=[]
    for p in points:
        if p in identify:
            continue
        orbit=[tuple((x+y)%n for x,y in zip(p,s)) for s in sorted(subgroup)]
        identify.update((q,len(orbits)) for q in orbit)
        orbits.append(orbit)
    adj=[]
    for i,orbit in enumerate(orbits):
        p=orbit[0]
        adj.append(sorted({identify[tuple((x+y)%n for x,y in zip(p,s))] for s in attack}-{i}))
    return orbits,adj

def search(n,step,budget,seed):
    made=graph(n,step)
    if not made:
        return
    orbits,adj=made
    data=[str(len(adj))]+[' '.join(map(str,[len(row),*row])) for row in adj]
    run=subprocess.run(['./walk',str(budget),str(seed)],input='\n'.join(data)+'\n',text=True,capture_output=True,check=True)
    ids=list(map(int,run.stdout.split()))
    points=sorted(p for i in ids for p in orbits[i])
    tag='_'.join(map(str,step))
    name=Path(f'witnesses/packing_{n}_{tag}.json')
    if not name.exists() or len(json.loads(name.read_text()))<len(points):
        name.write_text(json.dumps(points)+'\n')
    print(n,step,len(orbits),len(points),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('budget',type=int)
    parser.add_argument('seed',type=int)
    parser.add_argument('steps',nargs='+')
    a=parser.parse_args()
    for s in a.steps:
        search(a.n,tuple(map(int,s.split(','))),a.budget,a.seed)
