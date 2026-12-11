"""Find rational primal and dual witnesses for the translation-invariant theta LPs."""
from itertools import product, permutations
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog


def make_orbits(n):
    units = [k for k in range(n) if gcd(k, n) == 1]
    remaining = set(product(range(n), repeat=3))
    orbits = []
    while remaining:
        rep = min(remaining)
        orbit = {tuple(u*s*a % n for a, s in zip(perm, signs))
                 for perm in set(permutations(rep))
                 for signs in product((-1, 1), repeat=3) for u in units}
        remaining -= orbit
        orbits.append(orbit)
    return orbits, units


def mobius(k):
    if k == 1:
        return 1
    return -sum(mobius(i) for i in range(1,k) if k % i == 0)


def solve(n):
    orbits, units = make_orbits(n)
    reps = list(map(min, orbits))
    sizes = np.array(list(map(len, orbits)))
    # Averaging the character over Galois conjugates gives c_n(t)/phi(n).
    ram = [sum(j*mobius(n//j) for j in range(1,n+1) if gcd(n,t)%j==0)
           for t in range(n)]
    freq = np.array(reps)
    cols = []
    for orbit in orbits:
        dots = freq @ np.array(list(orbit)).T % n
        sums = np.array(ram)[dots].sum(axis=1)
        assert not any(sums % len(units))
        cols.append(sums // len(units))
    matrix = np.array(cols).T
    attacks = {tuple(a*k % n for a in v) for k in range(1,n)
               for v in product((-1,0,1),repeat=3) if any(v)}
    keep = [j for j, x in enumerate(reps) if any(x) and x not in attacks]
    mat = matrix[:,keep]
    for mode in ('theta','theta_plus_constraints'):
        nonnegative = mode != 'theta'
        res = linprog(-sizes[keep], A_ub=-mat, b_ub=np.ones(len(reps)),
                      bounds=(0 if nonnegative else None,None), method='highs')
        assert res.success, res.message
        def rat(x):
            return [Fraction(float(a)).limit_denominator(10**7) for a in x]
        x, y = rat(res.x), rat(-res.ineqlin.marginals)
        prod = mat.astype(object)
        assert all(a>=-1 for a in prod@x)
        assert all(a>=0 for a in y)
        assert all(a>=0 if nonnegative else a==0 for a in -prod.T@y-sizes[keep])
        assert not nonnegative or all(a>=0 for a in x)
        value = 1+sum(y)
        assert value == 1+sizes[keep]@x
        pack = lambda js, vs: [[list(reps[j]), str(q)] for j,q in zip(js,vs) if q]
        out = dict(n=n, mode=mode, value=str(value), primal=pack(keep,x),
                   dual=pack(range(len(y)),y))
        Path(f'logs/lp_{n}_{mode}.json').write_text(json.dumps(out,indent=1)+'\n')
        print(n, mode, len(orbits), value, flush=True)


if __name__ == '__main__':
    for order in (5,7,10,15,25,35,49):
        solve(order)
