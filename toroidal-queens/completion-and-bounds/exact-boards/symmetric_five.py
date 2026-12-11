"""Search orbit unions under cyclic coordinate permutations and global signed dilations."""
from itertools import product
from pathlib import Path
import json,subprocess
def search(mult,rot,t):
    P=list(product(range(5),repeat=5))
    D={tuple(i*s%5 for s in v) for v in product((-1,0,1),repeat=5) for i in (1,2)}-{(0,)*5}
    left=set(P);orbs=[];owner={}
    while left:
        p=min(left);one=[]
        while p in left:
            left.remove(p);one.append(p)
            p=tuple((mult*p[rot[j]]+t[j])%5 for j in range(5))
        if len(one)<=1 or any(tuple((x-y)%5 for x,y in zip(one[0],q)) in D for q in one[1:]):continue
        for q in one:owner[q]=len(orbs)
        orbs.append(one)
    sizes=set(map(len,orbs))
    if len(sizes)!=1 or not orbs:return
    inp=[str(len(orbs))]
    for i,o in enumerate(orbs):
        adj={owner[q] for d in D if (q:=tuple((x+y)%5 for x,y in zip(o[0],d))) in owner}
        inp.append(' '.join(map(str,[len(adj),*sorted(adj)])))
    run=subprocess.run(['./walk','1500000','345'],input='\n'.join(inp),text=True,capture_output=True,check=True)
    out=[p for v in map(int,run.stdout.split()) for p in orbs[v]]
    print(mult,rot,t,len(orbs),len(out),flush=True)
    path=Path('witnesses/five_code.json')
    if len(out)>len(json.loads(path.read_text())):path.write_text(json.dumps(out)+'\n')
if __name__=='__main__':
    for rot in [(1,2,3,4,0),(1,2,0,3,4),(1,0,3,2,4),(1,0,2,3,4),(1,2,3,0,4)]:
        for m in (1,2,4):
            for t in [(0,0,0,0,0),(1,0,0,0,0),(0,0,0,0,1)]:
                search(m,rot,t)
