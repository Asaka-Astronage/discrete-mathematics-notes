"""n=10, finer split.  A 53-set has >=5 parity classes with exactly 7 points (each class is a scaled copy
of Z_5^3, capacity Q_3(5)=7).  Translate a full class to class 0 (parity translations are transitive).
Symmetries of Z_10^3 fixing class 0: coordinate permutations, sign changes, multiplication by odd units
(1,3,7,9 -> all units mod 5) and even translations (-> all translations mod 5 by CRT).  They act on the
class-0 pattern as the full group  {x -> u*P*S*x + t} on Z_5^3, and permute the other classes, so we
enumerate class-0 pattern orbit representatives x ALL 84 deficit profiles of the other seven classes."""
import sys
from itertools import product, permutations
from multiprocessing import Pool
from collections import Counter
sys.path.insert(0, '.')
from sat_checks import CNF, cube_lines
from qcore import attack_moves

def sevensets():
    n = 5; mv = attack_moves(n, 3)
    cells = [c for c in product(range(n), repeat=3) if any(c) and c not in mv]
    out = []
    def rec(cur, start):
        if len(cur) == 7: out.append(tuple(cur)); return
        for i in range(start, len(cells)):
            c = cells[i]
            if all(tuple((a-b) % n for a, b in zip(c, d)) not in mv for d in cur[1:]): rec(cur+[c], i+1)
    rec([(0, 0, 0)], 0)
    return out

def canon(S):
    best = None
    for pm in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            for u in (1, 2):
                img = [tuple((u*sg[i]*p[pm[i]]) % 5 for i in range(3)) for p in S]
                for o in img:
                    T = tuple(sorted(tuple((a-b) % 5 for a, b in zip(q, o)) for q in img))
                    if best is None or T < best: best = T
    return best

def case(arg):
    rep, prof = arg
    pts, vid, lines = cube_lines(10)
    F = CNF(len(pts))
    for L in lines: F.amo([vid[p] for p in L])
    pars = list(product(range(2), repeat=3))
    lift = lambda a: a if a % 2 == 0 else a + 5
    P0 = {tuple(lift(a) for a in p) for p in rep}
    for p in pts:
        if tuple(x % 2 for x in p) == (0, 0, 0):
            F.add([vid[p]] if p in P0 else [-vid[p]])
    for b, par in enumerate(pars):
        if b == 0: continue
        lits = [vid[p] for p in pts if tuple(x % 2 for x in p) == par]
        F.at_most(lits, 7); F.at_least(lits, 7 - prof[b])
    return (rep, prof), F.solve(7200)[0]

if __name__ == '__main__':
    S7 = sevensets()
    reps = sorted({canon(S) for S in S7})
    print('rooted 7-sets', len(S7), 'orbit representatives', len(reps), flush=True)
    profs = [(0,) + c for c in product(range(4), repeat=7) if sum(c) == 3]
    jobs = [(r, p) for r in reps for p in profs]
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 16) as P:
        res = P.map(case, jobs, chunksize=1)
    print('n10 fine cases', len(jobs), 'exit codes', Counter(r for _, r in res), flush=True)
    print('non-UNSAT:', [c for c, r in res if r != 20][:10], flush=True)
    if any(code != 20 for _, code in res):
        raise SystemExit("At least one split case was not proved UNSAT")
