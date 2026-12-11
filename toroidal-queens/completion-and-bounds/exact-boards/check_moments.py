"""Check dual-line incidences without cross products, directly in the prime projective plane."""
from itertools import product
from pathlib import Path
import json
def run():
    D=list(map(tuple,json.loads(Path('logs/moment_order.json').read_text())))
    assert len(set(D))==13 and all(v in set(product((-1,0,1),repeat=3)) and next(x for x in v if x)==1 for v in D)
    for p in (5,7,11):
        pts={tuple(pow(next(a for a in v if a),-1,p)*x%p for x in v) for v in product(range(p),repeat=3) if any(v)}
        seen=set();counts=[]
        for v in D:
            line={q for q in pts if sum(x*y for x,y in zip(q,v))%p==0}
            counts.append(len(line&seen));seen.update(line)
        assert counts[:4]==list(range(4)) and min(counts[4:])>=4
        print(p,counts)
if __name__=='__main__':run()
