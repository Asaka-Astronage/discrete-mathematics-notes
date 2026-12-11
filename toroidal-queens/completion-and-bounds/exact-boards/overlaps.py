from itertools import product
from collections import Counter
def overlaps(p):
    D=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]
    def norm(x):return (x[2]-2*x[1]-4*x[0])%p
    def near(x):
        return {tuple((a-t*b)%p for a,b in zip(x,v)) for v in D for t in [norm(x)*pow(norm(v),-1,p)%p]}
    f=(0,0,1)
    A=near(f)
    hist=Counter()
    for q in product(range(p),repeat=3):
        if not norm(q) or len({min((a-b)%p,(b-a)%p) for a,b in zip(f,q)}-{0})<2:continue
        hist[len(A&near(q))]+=1
    print(p,hist)
if __name__=='__main__':
    for n in (11,13):overlaps(n)
