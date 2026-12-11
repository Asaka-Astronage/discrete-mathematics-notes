"""Find an order of the 13 dual lines that permits degree-three interpolation."""
from itertools import product,combinations
from math import gcd
from pathlib import Path
import json
def normal(a,b):
    q=[a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
    d=gcd(*q)*(1 if next(x for x in q if x)>0 else -1)
    return tuple(x//d for x in q)
def run():
    D=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]
    for seed in combinations(D,4):
        if any(len({normal(a,b) for b in seed if a!=b})!=3 for a in seed):continue
        seq=list(seed)
        while len(seq)<13:
            nxt=next((v for v in D if v not in seq and len({normal(v,w) for w in seq})>=4),None)
            if nxt is None:break
            seq.append(nxt)
        if len(seq)==13:
            Path('logs/moment_order.json').write_text(json.dumps(seq)+'\n')
            print([len({normal(v,w) for w in seq[:j]}) for j,v in enumerate(seq)])
            return
    raise ValueError('no order found')
if __name__=='__main__':run()
