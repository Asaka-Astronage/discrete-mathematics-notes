"""Independent checks of supplementary witnesses and finite screens."""
from itertools import combinations,product
from math import gcd
from pathlib import Path
import json

BASE=Path(__file__).resolve().parent

def physical_line_check(n,points):
    # A pivot normalized to +1 labels each coset by d-1 residues.
    d=len(points[0])
    for direction in product((-1,0,1),repeat=d):
        if next((v for v in direction if v),0)!=1:
            continue
        i=direction.index(1)
        keys={tuple((p[j]-direction[j]*p[i])%n for j in range(d) if j!=i)
              for p in points}
        assert len(keys)==len(points)

def layers():
    rows=json.loads((BASE/"inputs/layers25.json").read_text())
    points={(x,y,(2*y+t)%25) for x,t in rows for y in range(25)}
    assert len(points)==525
    for a,b in combinations(points,2):
        sizes={min((u-v)%25,(v-u)%25) for u,v in zip(a,b)}-{0}
        assert len(sizes)>=2
    physical_line_check(25,list(points))
    print("525 points on the order-25 cube pass all pair and line tests")

if __name__ == "__main__":
    layers()
