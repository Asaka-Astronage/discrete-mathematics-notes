"""Neutral exchanges and augmentations on the full board from multiple seed placements."""
from pathlib import Path
import numpy as np
from itertools import product
from collections import defaultdict
import json,sys
def search(trials,seed):
    rng=np.random.default_rng(seed);n=25
    P=np.array(list(product(range(n),repeat=3)),dtype=np.int16)
    keys=[]
    for v in product((-1,0,1),repeat=3):
        if next((s for s in v if s),0)!=1:continue
        k=next(i for i,s in enumerate(v) if s)
        a,b=[(P[:,j]-s*P[:,k])%n for j,s in enumerate(v) if j!=k]
        keys.append(625*len(keys)+25*a+b)
    keys=np.array(keys).T
    seeds=[p for p in Path('witnesses').glob('packing_25*.json') if len(json.loads(p.read_text()))==525]
    seeds.append(Path('../../inputs/layers25.json'))
    best=525
    for step in range(trials):
        if step%150==0:
            path=seeds[step//150%len(seeds)]
            current=json.loads(path.read_text())
            if len(current)==21:current=[(x,y,(2*y+b)%25) for x,b in current for y in range(25)]
            active={625*x+25*y+z for x,y,z in current}
        own=np.full(8125,-1);sel=np.fromiter(active,dtype=int);own[keys[sel]]=sel[:,None]
        bad=own[keys];cost=(bad>=0).sum(axis=1)
        avail=np.flatnonzero(cost==0)
        if avail.size:
            active.add(int(rng.choice(avail)))
        else:
            groups=defaultdict(list)
            for i in np.flatnonzero(cost<=2):
                mask=tuple(sorted(bad[i][bad[i]>=0]));groups[mask].append(int(i))
            choices=[]
            for blockers,candidates in groups.items():
                if len(blockers)==1:choices.extend((blockers,[q]) for q in candidates)
                if len(candidates)>=2:
                    for q in candidates:
                        for r in candidates:
                            if q<r and not (keys[q]==keys[r]).any():choices.append((blockers,[q,r]))
            if choices and rng.random()<.95:
                loss,gain=choices[rng.integers(len(choices))]
                active.difference_update(loss);active.update(gain)
            else:
                i=int(rng.choice(np.flatnonzero(cost==cost[cost>0].min())))
                active.discard(i);active.difference_update(bad[i]);active.add(i)
        if len(active)>best:
            best=len(active)
            Path('witnesses/drift25.json').write_text(json.dumps(P[sorted(active)].tolist())+'\n')
            print('new',step,best,flush=True);return
        if step%150==149:print('restart',step,len(active),flush=True)
if __name__=='__main__':search(*map(int,sys.argv[1:]))
