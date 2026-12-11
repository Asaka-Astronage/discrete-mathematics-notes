"""Enumerate all independent subsets containing the origin, by bitset recursion."""
from collections import Counter
from itertools import product

def enumerate_origin():
    points = list(product(range(5),repeat=3))
    rays = {tuple(k*i % 5 for i in v)
            for v in product((-1,0,1),repeat=3) for k in range(5)}
    compat = []
    for x in points:
        mask = 0
        for j,y in enumerate(points):
            if tuple((u-v)%5 for u,v in zip(x,y)) not in rays:
                mask |= 1 << j
        compat.append(mask)
    counts = Counter()
    best = []
    def visit(chosen, candidates):
        nonlocal best
        counts[len(chosen)] += 1
        if len(chosen) > len(best):
            best = chosen[:]
        while candidates:
            bit = candidates & -candidates
            j = bit.bit_length()-1
            candidates ^= bit
            visit(chosen + [j], candidates & compat[j])
    visit([0],compat[0])
    return dict(sorted(counts.items())), [points[i] for i in best]

if __name__ == "__main__":
    print(*enumerate_origin(), sep="\n")
