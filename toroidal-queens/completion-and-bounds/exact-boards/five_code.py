"""Search five-coordinate codes on the order-five torus invariant under a translation."""
from itertools import product
from pathlib import Path
import subprocess,json
def run(v):
    n=5
    grid=list(product(range(n),repeat=5)); group=[tuple(t*a%n for a in v) for t in range(n)] if any(v) else [(0,)*5]
    attack={tuple(t*x%n for x in p) for t in (1,2) for p in product((-1,0,1),repeat=5)}
    ids={};orbits=[]
    for p in grid:
        if p in ids:continue
        orb=[tuple((x+y)%n for x,y in zip(p,g)) for g in group]
        ids.update((q,len(orbits)) for q in orb);orbits.append(orb)
    data=[str(len(orbits))]
    for i,orb in enumerate(orbits):
        adj=sorted({ids[tuple((a+b)%n for a,b in zip(orb[0],s))] for s in attack}-{i})
        data.append(' '.join(map(str,[len(adj),*adj])))
    out=subprocess.run(['./walk','1200000','523'],input='\n'.join(data),text=True,capture_output=True,check=True)
    found=[q for j in map(int,out.stdout.split()) for q in orbits[j]]
    print(v,len(found),flush=True)
    name=Path('witnesses/five_code.json')
    if not name.exists() or len(found)>len(json.loads(name.read_text())):name.write_text(json.dumps(found)+'\n')
if __name__=='__main__':
    for k in range(2,6):
        for j in range(1,k//2+1):run((0,)*(5-k)+(1,)*j+(2,)*(k-j))
    run((0,)*5)
