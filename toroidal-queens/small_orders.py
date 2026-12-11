"""Explicit placements at orders four and five, checked against signed move lengths."""
from itertools import combinations,product

def four(d):
    rows=[]
    for head in product((0,1),repeat=d-1):
        b=(*head,0)
        rows.append(tuple(x+2*y for x,y in zip(b,(0,*head))))
    return rows

def five(k):
    return [tuple(c for t in a for c in (t,2*t%5)) for a in product(range(5),repeat=k)]

def check(n,points):
    for x,y in combinations(points,2):
        gaps={(a-b)%n for a,b in zip(x,y)}
        step=next(t for t in gaps if t)
        assert not gaps <= {0,step,-step%n}

if __name__=="__main__":
    for n,examples in [(4,[four(d) for d in range(1,9)]),
                       (5,[five(k) for k in range(1,4)])]:
        for points in examples:
            check(n,points)
        print(n,[(len(p[0]),len(p)) for p in examples])
