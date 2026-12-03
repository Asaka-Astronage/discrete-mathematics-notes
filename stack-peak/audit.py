"""Compare symbolic and grouped calculation with literal sums over lattice points."""
from itertools import product, permutations
from math import comb, factorial
from random import Random
import json
from collections import Counter

from edge_search import first_three
from excess import polynomials, structure, trees
from laminar_search import polynomial
from matchings import gamma, gamma_tree, packing_width, unpack
from profiles import Encoding


def literal(parents,copies,atoms):
    r=sum(atoms)
    start=0
    sets=[]
    for a in atoms:
        sets.append(list(range(start,start+a)))
        start+=a
    for i in reversed(range(1,len(sets))):
        sets[parents[i]]+=sets[i]
    # Directly multiply the possible coordinate choices for the unit simplices,
    # retaining each final lattice point just once.
    points={(0,)*r}
    for allowed, count in zip(sets,copies):
        for _ in range(count):
            out=set()
            for p in points:
                for i in allowed:
                    v=list(p);v[i]+=1
                    out.add(tuple(v))
            points=out
    e=sum(copies)
    width=(comb(e+r-1,e)*3**e).bit_length()
    motzkin=[sum(comb(m,2*k)*(comb(2*k,k)//(k+1))<<(k*width)
                 for k in range(m//2+1)) for m in range(e+1)]
    packed=0
    for v in points:
        q=1
        for m in v:
            q*=motzkin[m]
        packed+=q
    return unpack(packed,width)


def grouped_audit():
    rng=Random(89913)
    count=0
    for e in range(1,6):
        for tree in trees(e):
            ends=structure(tree)
            parents=[-1]+[max(i for i in range(v) if ends[i]>v) for v in range(1,e)]
            rows=polynomials(tree)
            for _ in range(6):
                a=[rng.randint(0 if i in parents else 1,2) for i in range(e)]
                bits=(2*e).bit_length()
                vals=[]
                for row in rows:
                    total=0
                    for key,c in row.items():
                        term=c
                        for size in a:
                            term*=size**(key% (1<<bits))
                            key>>=bits
                        total+=term
                    assert total%factorial(e)==0
                    vals.append(total//factorial(e))
                while vals and not vals[-1]:
                    vals.pop()
                q=literal(parents,[1]*e,a)
                assert tuple(vals)==polynomial(parents,[1]*e,a)==q
                count+=1
    return count


def permutation_audit():
    done=0
    for n in range(1,9):
        enc=Encoding(n)
        for pi in permutations(range(1,n+1)):
            coeff=gamma(pi)
            d=sum(a>b for a,b in zip(pi,pi[1:]))
            assert enc.coeff(enc.for_word(pi))==coeff
            assert (coeff+(0,)*(d+3))[d:d+3]==first_three(pi)
            done+=1
    return done


if __name__=='__main__':
    print(json.dumps(dict(grouped_literal_cases=grouped_audit(),
                          permutation_profiles_and_low_terms=permutation_audit())))
