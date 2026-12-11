"""Exact binary marginal experiment. Family enumeration uses compatibility only."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product

def drop(row,j):
    return row[:j]+row[j+1:]

def facets(table):
    return tuple(tuple(sorted(drop(row,i) for row in table))
                 for i in range(len(table[0])))

def count_families(d,h):
    words = list(product((0,1), repeat=d-1))
    tables = list(combinations_with_replacement(words,h))
    # For direction j the shared face with i<j omits coordinate i in this table.
    def face(t,i):
        return tuple(sorted(drop(row,i) for row in t))
    faces = [[face(t,i) for i in range(d-1)] for t in tables]
    lookup = [defaultdict(list) for _ in range(d)]
    for j in range(d):
        for k,f in enumerate(faces):
            lookup[j][tuple(f[:j])].append(k)
    def count(prefix):
        j = len(prefix)
        if j == d:
            return 1
        key = tuple(faces[k][j-1] for k in prefix)
        return sum(count(prefix+[k]) for k in lookup[j].get(key,()))
    return count([])

if __name__ == "__main__":
    for d,h in ((3,1),(3,2),(4,1),(4,2),(4,3),(5,3)):
        families = count_families(d,h)
        full = Counter(facets(t) for t in combinations_with_replacement(
            product((0,1),repeat=d),h))
        print(d,h,"compatible",families,"realizable",len(full),"max lifts",max(full.values()))
        if h <= d-2:
            assert families == len(full) and max(full.values()) == 1
