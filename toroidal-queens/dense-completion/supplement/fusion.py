"""Maximum sets in unions of two physical placements, via bipartite matching."""
from itertools import product
from pathlib import Path
import json,random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching,connected_components
from collections import Counter
rng=random.Random(1725)
def period_size(s):
    p=min(s)
    return sum(all(tuple((a+b-c)%25 for a,b,c in zip(r,q,p)) in s for r in s) for q in s)
def save(s):
    if len(s)>525 or period_size(s)==1:
        f=Path('witnesses/fusion25.json')
        if not f.exists() or len(s)>len(json.loads(f.read_text())):f.write_text(json.dumps(sorted(s))+'\n')
        return True
    return False
def solve():
    src=Path(__file__).resolve().parents[2] / 'completion-and-bounds/exact-boards/witnesses'
    seeds=[sorted(map(tuple,json.loads(p.read_text()))) for p in sorted(src.glob('packing_25*'))]
    seeds=[s for s in seeds if len(s)==525]
    seeds.append(sorted(map(tuple,json.loads((Path(__file__).resolve().parents[1] / 'witnesses/orbitB.json').read_text()))))
    assert len(seeds)==5
    steps=np.array(sorted({(0,0,0)}|{tuple((k*i)%25 for i in d) for d in product((-1,0,1),repeat=3) if any(d) for k in range(1,25)}))
    counts=Counter();first=False;certificates=[];instances=[]
    for si,A in enumerate(seeds):
        tab=np.full((25,25,25,13),-1,dtype=np.int16);fill=np.zeros((25,25,25),int)
        for i,q in enumerate(A):
            where=tuple(((steps+q)%25).T);tab[where+(fill[where],)]=i;fill[where]+=1
        for j in range(850):
            if j<625:
                bi=si;B=np.asarray(A)
                # x is a unit for nonzero-x periods, otherwise y is a unit.
                shift=(j//25,0,j%25) if si==0 else (0,j//25,j%25)
            else:
                bi=rng.randrange(len(seeds));B=np.asarray(seeds[bi]);shift=tuple(rng.randrange(25) for _ in range(3))
            B=(B+np.array(shift))%25;cols=tab[tuple(B.T)];rs,cs=np.where(cols>=0)
            g=csr_matrix((np.ones(len(rs),dtype=np.int8),(rs,cols[rs,cs])),shape=(525,525))
            mate=maximum_bipartite_matching(g,perm_type='column')
            counts[525+sum(mate<0)]+=1
            # A closure contains all right vertices reachable from unmatched lefts
            # (or from a chosen component when a perfect matching exists).
            inv=np.full(525,-1);inv[mate[mate>=0]]=np.flatnonzero(mate>=0)
            if min(mate)<0:
                reach=set(np.flatnonzero(mate<0));old=-1
                while len(reach)!=old:
                    old=len(reach);neighbors={int(i) for r in reach for i in cols[r] if i>=0}
                    reach.update(inv[i] for i in neighbors if inv[i]>=0)
                s={q for i,q in enumerate(A) if i not in neighbors}|{tuple(map(int,B[r])) for r in reach}
                save(s);print('improved',len(s),si,j,flush=True);return
            instances.append((si,bi,*shift));certificates.append(mate.astype(np.int16))
            if first:continue
            # For a sink strongly connected component, taking its B part costs only its A mates.
            edges=csr_matrix((np.ones(len(rs),dtype=np.int8),(rs,inv[cols[rs,cs]])),shape=(525,525))
            nc,labels=connected_components(edges,directed=True,connection='strong')
            if nc==1:continue
            outward=set(labels[rs[labels[rs]!=labels[inv[cols[rs,cs]]]]])
            for k in set(range(nc))-outward:
                chosen=np.flatnonzero(labels==k)
                if len(chosen)==525:continue
                if all(tuple(B[r])==A[mate[r]] for r in chosen):continue
                deleted=set(mate[chosen]);s={q for i,q in enumerate(A) if i not in deleted}|{tuple(map(int,B[r])) for r in chosen}
                if save(s):first=True;print('aperiodic',len(s),si,j,len(chosen),flush=True);break
        print('source',si,'cumulative',dict(counts),flush=True)
    np.savez_compressed("logs/fusion_matches.npz",boards=np.asarray(seeds,dtype=np.int16),cases=np.asarray(instances,dtype=np.int16),matches=np.asarray(certificates))
if __name__=='__main__':solve()
