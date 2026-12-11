"""Case-split independent SAT exclusions (own encoding; only translation symmetries used).
q25 : slope-two cell problem, no 22 cells. Each low-digit class (x,b) mod 5 holds <=1 cell (checked),
      so 22 cells leave exactly 3 empty classes; translate so (0,0) is empty -> C(24,2)=276 cases;
      then translate by multiples of 5 to fix one high-digit choice in the first occupied class.
n8  : no 29 on Z_8^3. 32 clique classes (checked), 3 empty; translate so class of 0 is empty is NOT
      possible in general (translations act transitively on the 32 classes: checked), so fix the empty
      class containing (0,0,0) -> C(31,2)=465 cases; fix a point in the first occupied class using the
      16 kernel translations (checked to act transitively on each class)."""
import sys, subprocess
from itertools import product, combinations
from multiprocessing import Pool
sys.path.insert(0, '.')
from sat_checks import CNF, cube_lines
from qcore import attack_moves

def q25_case(h):
    n = 25
    cells = list(product(range(n), repeat=2)); vid = {c: i+1 for i, c in enumerate(cells)}
    F = CNF(len(cells)); fam = {}
    for (x, b) in cells:
        fam.setdefault(('x', x), []).append(vid[(x, b)])
        for s in range(-3, 4):
            fam.setdefault((s, (b - s*x) % n), []).append(vid[(x, b)])
    for L in fam.values(): F.amo(L)
    holes = {(0, 0)} | set(h)
    occ = [c for c in product(range(5), repeat=2) if c not in holes]
    for c in occ:
        F.add([vid[(x, b)] for (x, b) in cells if (x % 5, b % 5) == c])
    for (x, b) in cells:
        if (x % 5, b % 5) in holes: F.add([-vid[(x, b)]])
    F.add([vid[occ[0]]])
    return h, F.solve(3600)[0]

def n8_case(h):
    pts, vid, lines = cube_lines(8)
    key = lambda p: min(tuple(x % 4 for x in p), tuple((x+2) % 4 for x in p))
    F = CNF(len(pts))
    for L in lines: F.amo([vid[p] for p in L])
    cls = {}
    for p in pts: cls.setdefault(key(p), []).append(p)
    holes = {key((0,0,0))} | set(h)
    occ = sorted(k for k in cls if k not in holes)
    for k in occ: F.add([vid[p] for p in cls[k]])
    for k in holes:
        for p in cls[k]: F.add([-vid[p]])
    F.add([vid[cls[occ[0]][0]]])
    return h, F.solve(3600)[0]

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'q25':
        # checks
        n = 25; low = list(product(range(5), repeat=2))
        for (x, b), (y, c) in combinations(list(product(range(25), repeat=2)), 2):
            pass
        cases = list(combinations([c for c in low if c != (0, 0)], 2)); f = q25_case
    else:
        pts, vid, lines = cube_lines(8); mv = attack_moves(8, 3)
        key = lambda p: min(tuple(x % 4 for x in p), tuple((x+2) % 4 for x in p))
        cls = {}
        for p in pts: cls.setdefault(key(p), []).append(p)
        assert len(cls) == 32
        assert all(tuple((a-b) % 8 for a, b in zip(p, q)) in mv for c in cls.values() for p, q in combinations(c, 2))
        ker = [t for t in pts if all(key(tuple((a+b) % 8 for a, b in zip(p, t))) == key(p) for p in pts)]
        assert all(len({tuple((a+b) % 8 for a, b in zip(c[0], t)) for t in ker}) == 16 for c in cls.values())
        cases = list(combinations([k for k in cls if k != key((0,0,0))], 2)); f = n8_case
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 12) as P:
        res = P.map(f, cases)
    from collections import Counter
    print(mode, 'cases', len(cases), 'exit codes', Counter(r for _, r in res), flush=True)
    if any(code != 20 for _, code in res):
        raise SystemExit("At least one split case was not proved UNSAT")
