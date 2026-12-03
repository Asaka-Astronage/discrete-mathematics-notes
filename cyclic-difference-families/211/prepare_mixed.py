"""Normalize the mixed search to seeds containing 0 and 1."""
from collections import Counter
from itertools import combinations
from search import P, make_fixed


def prepare():
    classes, col, rows, _, _ = make_fixed()
    full = (1 << 35)-1
    scalings = [[col[a*orbit[0] % P] for orbit in classes] for a in (o[0] for o in classes)]
    def scale(mask, perm):
        return sum(1 << perm[i] for i in range(35) if mask >> i & 1)

    pairs = {}
    count = 0
    for a,b in combinations(rows, 2):
        if not a & b:
            count += 1
            pairs.setdefault(a | b, (a,b))
    # Representatives of unions, recording one decomposition for each.
    visited = set()
    targets = []
    for union, (a,b) in sorted(pairs.items()):
        if union in visited:
            continue
        orbit = {scale(union, perm) for perm in scalings}
        assert orbit <= pairs.keys()
        visited.update(orbit)
        # A solution must use class c in the seed. Rotate the common scale
        # so that this class contains 1. The fixed rows are scaled with it.
        c = next(i for i in range(35) if not union >> i & 1)
        factor = pow(classes[c][0], -1, P)
        fixed = [sorted(x*factor % P for x in rows[m]) for m in (a,b)]
        perm = [col[factor*o[0] % P] for o in classes]
        left = full ^ scale(union, perm)
        assert left & 1
        targets.append((left, fixed))
    print("disjoint pairs", count, "unions",len(pairs), "union orbits", len(targets))
    with open("mixed-input.txt","w") as f:
        print(*(col.get(i, 35) for i in range(P)), file=f)
        for left, fixed in targets:
            print(left, *fixed[0], *fixed[1], file=f)


if __name__ == "__main__":
    prepare()
