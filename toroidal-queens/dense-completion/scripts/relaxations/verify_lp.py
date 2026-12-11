"""Independent group-ring verification of saved primal and dual vectors."""
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import json
import numpy as np


def canonical(x, n, units):
    return min(tuple(sorted(min(a*u % n, -a*u % n) for a in x)) for u in units)


def cyclotomic(n, polys):
    # Divide X^n-1 by the monic cyclotomic factors for proper divisors.
    f = [-1] + [0]*(n-1) + [1]
    for j, g in polys.items():
        if n % j:
            continue
        q = [0]*(len(f)-len(g)+1)
        for k in reversed(range(len(q))):
            q[k] = f[k+len(g)-1]
            for i, c in enumerate(g):
                f[k+i] -= q[k]*c
        assert not any(f)
        f = q
    return f


def verify(n):
    units = [i for i in range(1,n) if gcd(i,n)==1]
    groups = {}
    for v in product(range(n), repeat=3):
        groups.setdefault(canonical(v,n,units),[]).append(v)
    reps = sorted(groups)
    freq = np.array(reps)
    polys = {}
    for k in range(1,n+1):
        if n%k == 0:
            polys[k] = cyclotomic(k,polys)
    phi = polys[n]
    transform = []
    for key in reps:
        orbit = np.array(groups[key])
        # Histogram gives the entire polynomial in a primitive nth root of unity.
        rows = freq @ orbit.T % n
        col = []
        for row in rows:
            c = np.bincount(row,minlength=n).tolist()
            for j in reversed(range(n-len(phi)+1)):
                coeff = c[j+len(phi)-1]
                for i,v in enumerate(phi):
                    c[j+i] -= coeff*v
            assert not any(c[1:])
            col.append(c[0])
        transform.append(col)
    transform = np.array(transform,dtype=object).T
    sizes = np.array([len(groups[v]) for v in reps])
    attack = lambda v: len({min(a,n-a) for a in v if a}) == 1
    free = [i for i,v in enumerate(reps) if any(v) and not attack(v)]
    for mode in ('theta','theta_plus_constraints'):
        path = Path('logs') / f'lp_{n}_{mode}.json'
        data = json.loads(path.read_text())
        def expand(name):
            sparse = {tuple(key): Fraction(val) for key,val in data[name]}
            assert sparse.keys() <= groups.keys()
            return np.array([sparse.get(key,0) for key in reps],dtype=object)
        x = expand('primal')
        assert not x[0] and all(not x[i] for i,v in enumerate(reps) if attack(v))
        x[0] = 1
        nonnegative = data['mode'] != 'theta'
        assert not nonnegative or min(x)>=0
        assert min(transform@x)>=0
        y = expand('dual')
        assert min(y)>=0
        slack = (-y@transform-sizes)[free]
        assert all(a>=0 if nonnegative else a==0 for a in slack)
        assert sizes@x == 1+sum(y) == Fraction(data['value'])
        print(n,data['mode'],sizes@x,'exact; characters covered',sum(sizes))


if __name__=='__main__':
    for n in (10,15,25):
        verify(n)
