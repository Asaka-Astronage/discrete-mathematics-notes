"""Physical representatives and high-digit colors from signed normal invariants."""
from itertools import product
from pathlib import Path
import json
for period in [(0,1,2),(1,1,2)]:
    Q=json.loads(Path('logs/carry_'+''.join(map(str,period))+'.json').read_text())
    assert len({tuple(x%5 for x in q) for q in Q})==len(Q)==125
    checks=bad=0
    for v in product((-1,0,1),repeat=3):
        if next((x for x in v if x),0)!=1:continue
        k=v.index(1);j,l=[i for i in range(3) if i!=k]
        # Cross product annihilates both v and period exactly over Z.
        N=[period[(i+1)%3]*v[(i+2)%3]-period[(i+2)%3]*v[(i+1)%3] for i in range(3)]
        bins={}
        for q in Q:
            key=((q[j]-v[j]*q[k])%5,(q[l]-v[l]*q[k])%5)
            bins.setdefault(key,[]).append(sum(a*b for a,b in zip(q,N))%25)
        for vs in bins.values():
            assert len(vs)==5 and len({v%5 for v in vs})==1
            assert sum(v//5 for v in vs)%5==0
            checks+=1;bad+=len(set(vs))!=5
    print(period,'verified first-moment groups',checks,'repeated-color groups',bad)
