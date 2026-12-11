"""Independent checks. Imports no search modules. Use from any working directory."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random
import json
import numpy as np

BASE = Path(__file__).resolve().parent

def cube():
    cells = list(product(range(5),repeat=3))
    def compatible(a,b):
        lengths = {min((x-y)%5,(y-x)%5) for x,y in zip(a,b)}
        return {1,2} <= lengths
    origin = (0,0,0)
    candidates = [x for x in cells if compatible(x,origin)]
    # Independence polynomial by deleting a pivot or taking it and deleting its neighbors.
    neighbors = []
    for i,x in enumerate(candidates):
        neighbors.append(sum(1 << j for j,y in enumerate(candidates)
                             if i != j and not compatible(x,y)))
    @cache
    def poly(mask):
        if not mask:
            return (1,)
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << i)
        without = poly(rest)
        with_pivot = (0,) + poly(rest & ~neighbors[i])
        return tuple((without[j] if j<len(without) else 0) +
                     (with_pivot[j] if j<len(with_pivot) else 0)
                     for j in range(max(len(without),len(with_pivot))))
    result = poly((1 << len(candidates))-1)
    assert result == (1,72,1452,10504,28458,25824,5712)
    witness = [(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)]
    assert all(compatible(x,y) for x,y in combinations(witness,2))
    print("cube origin coefficients",result,"optimal placements",result[-1]*125//7)

def fill(n,d,removed):
    # For each direction check physical attack rays through each proposed addition.
    # Candidate additions come from intersecting coordinate-slice deficits.
    rows = set(product(range(n),repeat=d-1))
    complete = {(x,*t) for t in rows
                for x in [(-sum(2**(j+1)*t[j] for j in range(d-1)))%n]}
    holes = set(removed)
    assert holes <= complete
    present = complete - holes
    def omit(t,i):
        return t[:i]+t[i+1:]
    gaps = [rows - {omit(t,i) for t in present} for i in range(d)]
    choices = [tuple(sorted({g[j if j<i else j-1] for g in gaps[i]}))
               for j in range(d) for i in [(j+1)%d]]
    # Axis compatibility may allow surplus candidates. Check all choices.
    viable = [x for x in product(*choices) if all(omit(x,i) in gaps[i] for i in range(d))]
    solutions = []
    for extra in combinations(viable,len(holes)):
        if any({omit(t,i) for t in extra} != gaps[i] for i in range(d)):
            continue
        forbidden = present|set(extra)
        for x in extra:
            for ray in product((-1,0,1),repeat=d):
                if not any(ray):
                    continue
                assert all(tuple((a+k*b)%n for a,b in zip(x,ray)) not in forbidden
                           for k in range(1,n))
        solutions.append(set(extra))
    assert solutions == [holes]
    print("unique physical completion",n,d,sorted(holes))

def marginal_check(d,h):
    # Independent encoding: integer row masks and binary face-count vectors.
    words = range(1 << d)
    def compress(x,k):
        return ((x >> (k+1)) << k) | (x % (1 << k))
    def margin(t,i):
        return tuple(sorted(compress(x,i) for x in t))
    possible = list(combinations_with_replacement(range(1 << (d-1)),h))
    checks = {(t,j): margin(t,j) for t in possible for j in range(d-1)}
    global_counts = Counter(tuple(margin(s,i) for i in range(d))
                            for s in combinations_with_replacement(words,h))
    # Build all coherent families by pairwise joins. Compare families individually.
    active = [()]
    for i in range(d):
        next_level = []
        for partial in active:
            choices = (t for t in possible if all(checks[t,j] == checks[u,i-1]
                                                   for j,u in enumerate(partial)))
            next_level.extend(partial+(t,) for t in choices)
        active = next_level
    assert set(global_counts) <= set(active)
    if h <= d-2:
        assert set(global_counts) == set(active) and max(global_counts.values()) == 1
    print("face join",d,h,len(active),len(global_counts),max(global_counts.values()))

if __name__ == "__main__":
    cube()
    fill(11,3,[(0,4,9)])
    fill(17,4,[(2,11,15,15),(6,14,10,12)])
    # Shared-coordinate and composite-order cases.
    fill(17,4,[(0,0,0,0),(15,1,0,0)])
    fill(121,3,[(0,0,0)])
    for d,h in ((3,1),(3,2),(4,1),(4,2),(4,3),(5,3)):
        marginal_check(d,h)
