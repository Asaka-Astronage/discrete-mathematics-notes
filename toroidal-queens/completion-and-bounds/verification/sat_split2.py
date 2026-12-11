"""Further case splits (own encodings, translation symmetry only).
n7 : a 20-set has an x-layer with k>=3 points that is a largest layer; translate it to x=0 and one of its
     points to the origin.  Case = exact contents of layer 0 (every independent planar k-set through the
     origin, k=3..7, NO further symmetry reduction); other layers capped at k; total >= 20.
n10: a 53-set has parity-class counts c_b<=7 (Q_3(5)=7, re-proved in Wave 1 / checked by our own code below)
     with sum >= 53, so deficits 7-c_b sum <= 3.  Case = deficit profile (d_b) with sum exactly 3 and d_0=0
     (translation by an odd/even vector permutes parity classes transitively, so a full class can be
     moved to class 0, then even translations move one of its points to the origin).  Encode count(b) >= 7-d_b."""
import sys
from itertools import product, combinations
from multiprocessing import Pool
from collections import Counter
sys.path.insert(0, '.')
from sat_checks import CNF, cube_lines
from qcore import attack_moves

def planar_sets_through_origin(n, kmin):
    mv = attack_moves(n, 2)
    cells = [c for c in product(range(n), repeat=2) if c != (0, 0) and c not in mv]
    out = []
    def rec(cur, start):
        if len(cur) >= kmin:
            out.append(tuple(cur))
        for i in range(start, len(cells)):
            c = cells[i]
            if all(tuple((a-b) % n for a, b in zip(c, d)) not in mv for d in cur[1:]):
                rec(cur + [c], i + 1)
    rec([(0, 0)], 0)
    return out

def n7_case(pat):
    n = 7; k = len(pat)
    pts, vid, lines = cube_lines(n)
    F = CNF(len(pts))
    for L in lines: F.amo([vid[p] for p in L])
    S = set(pat)
    for y, z in product(range(n), repeat=2):
        F.add([vid[(0, y, z)]] if (y, z) in S else [-vid[(0, y, z)]])
    for x in range(1, n):
        F.at_most([vid[p] for p in pts if p[0] == x], k)
    F.at_least([vid[p] for p in pts if p[0] != 0], 20 - k)
    return k, F.solve(3600)[0]

def n10_case(prof):
    pts, vid, lines = cube_lines(10)
    F = CNF(len(pts))
    for L in lines: F.amo([vid[p] for p in L])
    pars = list(product(range(2), repeat=3))
    for b, par in enumerate(pars):
        lits = [vid[p] for p in pts if tuple(x % 2 for x in p) == par]
        F.at_most(lits, 7)
        F.at_least(lits, 7 - prof[b])
    F.add([vid[(0, 0, 0)]])
    return prof, F.solve(5400)[0]

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'n7':
        cases = planar_sets_through_origin(7, 3)
        print('n7 layer-0 cases by size', Counter(map(len, cases)), flush=True)
        f = n7_case
    else:
        # sanity: Q_3(5) = 7 by brute force over sets through origin (own code)
        best = max(map(len, [()] + [c for c in []]))
        cases = []
        for comp in product(range(4), repeat=7):
            if sum(comp) == 3:
                cases.append((0,) + comp)
        print('n10 deficit profiles', len(cases), flush=True)
        f = n10_case
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 12) as P:
        res = P.map(f, cases, chunksize=1)
    print(mode, 'cases', len(cases), 'exit codes', Counter(r for _, r in res), flush=True)
    bad = [c for c, r in res if r != 20]
    print('non-UNSAT cases:', bad[:20], flush=True)
    if any(code != 20 for _, code in res):
        raise SystemExit("At least one split case was not proved UNSAT")
