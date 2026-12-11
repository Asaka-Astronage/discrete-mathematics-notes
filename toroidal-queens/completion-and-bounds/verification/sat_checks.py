"""Independent SAT exclusions with my own encodings (no Wave 2 code), solved by kissat.

usage: python sat_checks.py MODE [timeout_seconds]
  n7      : no 20 independent queens on Z_7^3          (origin fixed by translation only)
  n8      : no 29 on Z_8^3                              (origin fixed + clique classes as AMO)
  n10     : no 53 on Z_10^3                             (origin fixed + parity-class capacity 7)
  q25     : slope-two orbit quotient (cells (x,b) mod 25, 8 line families) has no 22 cells
  n7sym   : like n7 but adds: x-layer 0 has >= 3 points (valid: some layer has >=3; translate it to 0
            and a point of it to the origin)
The only symmetry used in n7/n8/n10/q25 is translation (put one chosen point at the origin), which is
trivially valid for a Cayley graph.
"""
import sys, subprocess, time, itertools
from itertools import product, combinations
sys.path.insert(0, __import__('os').path.dirname(__file__))
from qcore import directions


class CNF:
    def __init__(self, nv):
        self.nv = nv; self.cl = []
    def new(self):
        self.nv += 1; return self.nv
    def add(self, c):
        self.cl.append(c)
    def amo(self, lits):
        for a, b in combinations(lits, 2):
            self.add([-a, -b])
    def at_least(self, lits, k):
        """Sequential counter: R[i][j] true => at least j of the first i literals are true."""
        if k <= 0:
            return
        prev = [None] * (k + 1)  # prev[j] var for i-1, j>=1 ; None means false
        for i, x in enumerate(lits, 1):
            cur = [None] * (k + 1)
            for j in range(1, min(i, k) + 1):
                r = self.new(); cur[j] = r
                # r -> prev[j] or x ;  r -> prev[j] or prev[j-1] (prev[0] = true)
                c1 = [-r, x] + ([prev[j]] if prev[j] else [])
                self.add(c1)
                if j > 1:
                    c2 = [-r] + ([prev[j]] if prev[j] else []) + ([prev[j-1]] if prev[j-1] else [])
                    self.add(c2)
            prev = cur
        assert prev[k] is not None
        self.add([prev[k]])
    def at_most(self, lits, k):
        self.at_least([-l for l in lits], len(lits) - k)
    def solve(self, timeout):
        data = f'p cnf {self.nv} {len(self.cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in self.cl)
        t0 = time.time()
        r = subprocess.run(['kissat', '-q', f'--time={timeout}'], input=data, text=True, capture_output=True)
        return r.returncode, time.time() - t0, r.stdout


def cube_lines(n, d=3):
    pts = list(product(range(n), repeat=d))
    vid = {p: i + 1 for i, p in enumerate(pts)}
    lines = set()
    for v in directions(d):
        for p in pts:
            L = frozenset(tuple((a + t * b) % n for a, b in zip(p, v)) for t in range(n))
            lines.add(L)
    return pts, vid, lines


def cube_cnf(n, target):
    pts, vid, lines = cube_lines(n)
    F = CNF(len(pts))
    for L in lines:
        F.amo([vid[p] for p in L])
    F.add([vid[(0, 0, 0)]])
    return pts, vid, F


def mode_n7(timeout, sym=False):
    pts, vid, F = cube_cnf(7, 20)
    if sym:
        F.at_least([vid[p] for p in pts if p[0] == 0], 3)
    F.at_least([vid[p] for p in pts], 20)
    return F.solve(timeout)


def mode_n8(timeout):
    pts, vid, F = cube_cnf(8, 29)
    cls = {}
    for p in pts:
        key = min(tuple(x % 4 for x in p), tuple((x + 2) % 4 for x in p))
        cls.setdefault(key, []).append(vid[p])
    assert len(cls) == 32
    # sanity: each class is a clique in the attack graph (checked, not assumed)
    from qcore import attack_moves
    mv = attack_moves(8, 3)
    inv = {v: p for p, v in vid.items()}
    for c in cls.values():
        for a, b in combinations(c, 2):
            assert tuple((x - y) % 8 for x, y in zip(inv[a], inv[b])) in mv
    for c in cls.values():
        F.amo(c)
    F.at_least([vid[p] for p in pts], 29)
    return F.solve(timeout)


def mode_n10(timeout):
    pts, vid, F = cube_cnf(10, 53)
    for par in product(range(2), repeat=3):
        F.at_most([vid[p] for p in pts if tuple(x % 2 for x in p) == par], 7)
    F.at_least([vid[p] for p in pts], 53)
    return F.solve(timeout)


def mode_q25(timeout):
    n = 25
    cells = list(product(range(n), repeat=2))
    vid = {c: i + 1 for i, c in enumerate(cells)}
    F = CNF(len(cells))
    fam = {}
    for (x, b) in cells:
        fam.setdefault(('x', x), []).append(vid[(x, b)])
        for s in range(-3, 4):
            fam.setdefault((s, (b - s * x) % n), []).append(vid[(x, b)])
    for L in fam.values():
        F.amo(L)
    F.add([vid[(0, 0)]])
    F.at_least([vid[c] for c in cells], 22)
    return F.solve(timeout)


if __name__ == '__main__':
    mode = sys.argv[1]; to = int(sys.argv[2]) if len(sys.argv) > 2 else 3600
    if mode == 'n7sym':
        rc, dt, out = mode_n7(to, sym=True)
    else:
        rc, dt, out = globals()['mode_' + mode](to)
    print(mode, 'kissat exit', rc, '(20=UNSAT, 10=SAT, 0=unknown/timeout)', f'{dt:.1f}s', flush=True)
