"""Independent orbit, layer, and finite witness counts appearing in the tables."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
def planar(n):
    # Row scan, either use the row once or skip it.
    counts=Counter()
    def scan(x,occupied,plus,minus,count):
        if x==n:counts[count]+=1;return
        scan(x+1,occupied,plus,minus,count)
        for y in range(n):
            if y in occupied or (y+x)%n in plus or (y-x)%n in minus:continue
            scan(x+1,occupied|{y},plus|{(y+x)%n},minus|{(y-x)%n},count+1)
    scan(0,set(),set(),set(),0)
    print('independent planar populations',n,[counts[k] for k in range(n+1)])
def actual(n):
    # Root at origin. Over these primes any two different global lifts disagree in >=13 points per side.
    D={tuple(t*a%n for a in v) for t in range(n) for v in product((-1,0,1),repeat=3)}
    allowed=[p for p in product(range(n),repeat=3) if p not in D]
    c=sum(tuple((a-b)%n for a,b in zip(p,q)) not in D for p,q in combinations(allowed,2))
    print('actual labeled point sets masses 1,2,3',n,[n**3,n**3*len(allowed)//2,n**3*c//3])
def dual():
    y=dict((tuple(k),Fraction(x)) for k,x in json.loads(Path('logs/five_lp.json').read_text()))
    pts=list(product(range(5),repeat=5))
    groups={}
    for p in pts:
        a=sum(t in (1,4) for t in p);b=sum(t in (2,3) for t in p)
        groups.setdefault(tuple(sorted((a,b))),[]).append(p)
    # Average each frequency orbit directly on one fixed displacement. Divide by orbit size.
    for k,S in groups.items():
        if k[0]==0:continue
        q=S[0]
        lower=Fraction(0)
        for f,w in y.items():
            Q=groups[f]
            m=sum(sum(a*b for a,b in zip(q,p))%5==0 for p in Q)
            lower+=w*Fraction(5*m-len(Q),4*len(Q))
        assert lower<=-1
    print('five-dimensional rational dual',1+sum(y.values()))
if __name__=='__main__':
    for n in (7,8):planar(n)
    for n in (3,5):actual(n)
    dual()
