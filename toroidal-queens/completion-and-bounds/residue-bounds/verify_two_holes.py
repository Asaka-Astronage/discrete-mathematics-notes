"""Enumerate centered missing-line pairs using plane counts only (no sign-case proof)."""
from itertools import product, combinations_with_replacement
from collections import defaultdict


dirs = [v for v in product((0,1,-1), repeat=3) if any(v) and next(t for t in v if t)==1]
axes = [tuple(int(k==i) for k in range(3)) for i in range(3)]
dot = lambda a,b: sum(i*j for i,j in zip(a,b))


def audit(n):
    def pair(x):  # one representative for the pair of opposite points
        return min(tuple(t%n for t in x),tuple(-t%n for t in x))

    def quotient(v,x):
        k = v.index(1)
        return pair([x[j]-v[j]*x[k] for j in range(3)])

    normals = {v:[w for w in dirs if dot(v,w)==0] for v in dirs}
    pools = {v:{quotient(v,x) for x in product(range(n),repeat=3)
                if x[v.index(1)]==0} for v in dirs}
    # Pre-index all line labels by their first and second coordinate marginals.
    tables = {}
    for v in dirs:
        norms = [w for w in normals[v] if w.count(0)>=1]
        table = defaultdict(set)
        for x in pools[v]:
            key = tuple(pair([dot(w,x)])[0] for w in norms)
            table[key].add(x)
        tables[v] = norms,table
    relevant = [w for w in dirs if all(w)]
    cases = 0
    for a in combinations_with_replacement(range(n//2+1),3):
        for twisted in (False, True):
            # With an inactive coordinate, every axial pairing is coherent up to signs.
            if twisted and not all(a):
                continue
            axial = {}
            for i,v in enumerate(axes):
                x = list(a)
                if twisted:
                    x[max(j for j in range(3) if j!=i)] *= -1
                axial[v] = quotient(v,x)
            if any(not any(x) for x in axial.values()):
                continue  # duplicate labels in an axial hole set
            observed = {}
            for v,x in axial.items():
                for w in normals[v]:
                    b = pair([dot(w,x)])[0]
                    assert observed.setdefault(w,b)==b
            domains = {}
            for v in dirs:
                norms,table = tables[v]
                domains[v] = {x for x in table.get(tuple(observed[w] for w in norms),())
                              if any(x)}
            # The three directions in each of the following planes must have the same
            # missing w-multiset. Iterated domain pruning only discards impossibilities.
            changed = True
            while changed and all(domains.values()):
                changed = False
                for w in relevant:
                    vs = [v for v in dirs if w in normals[v]]
                    common = set.intersection(*[{pair([dot(w,x)])[0] for x in domains[v]}
                                                for v in vs])
                    for v in vs:
                        new = {x for x in domains[v] if pair([dot(w,x)])[0] in common}
                        changed |= new!=domains[v]
                        domains[v] = new
            if all(domains.values()):
                assert not twisted
                assert all(xs=={quotient(v,a)} for v,xs in domains.items())
            cases += 1
    print(n,'normalized axial families checked',cases,flush=True)


if __name__=='__main__':
    for n in (3,5,7,9,11,15,25,35,49):
        audit(n)
