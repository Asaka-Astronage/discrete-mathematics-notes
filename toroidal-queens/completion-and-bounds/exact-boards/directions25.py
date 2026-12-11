"""Screen full-cycle translation symmetries up to actual queen graph symmetries."""
from itertools import product,permutations
from packing import search
from math import gcd
def run():
    n=25
    units=[i for i in range(n) if gcd(i,n)==1]
    remaining={v for v in product(range(n),repeat=3) if {min(t%5,-t%5) for t in v}>={1,2}}
    cases=[]
    while remaining:
        v=min(remaining);cases.append(v)
        for w in permutations(v):
            for s in product((-1,1),repeat=3):
                for a in units:remaining.discard(tuple(x*y*a%n for x,y in zip(w,s)))
    print('orbits',len(cases),flush=True)
    for k,v in enumerate(cases):search(25,v,250000,314+k)
if __name__=='__main__':run()
