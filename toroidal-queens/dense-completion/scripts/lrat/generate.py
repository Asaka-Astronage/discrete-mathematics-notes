"""Deterministic geometric reductions and CaDiCaL certificate generation."""
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE / "cases"
CHECK = os.environ.get("QUEENS_CHECK_INPUTS") == "1"
REGENERATE = os.environ.get("QUEENS_REGENERATE") == "1"
# Input-only replay reads the portable manifest and uses temporary DIMACS files.
MANIFEST = HERE.parents[1] / "witnesses" / "certs_manifest.json"
RECORDS = {r["case"]: r for r in json.loads(MANIFEST.read_text())["cases"]} if CHECK else {}
SEEN = set()
SIGNS = (-1, 0, 1)


def grid(n, d):
    return list(product(range(n), repeat=d))


def moves(n, d):
    return {tuple(t*x % n for x in v) for v in product(SIGNS, repeat=d)
            if any(v) for t in range(1, n)}


def gap(p, q, n):
    return tuple((x-y) % n for x, y in zip(p, q))


class Formula:
    def __init__(self, points, n, bad):
        self.ids = {p: i for i, p in enumerate(points, 1)}
        self.nv = len(points)
        self.clauses = [(-self.ids[p], -self.ids[q]) for p, q in combinations(points, 2)
                        if gap(p, q, n) in bad]

    def at_least(self, literals, k):
        if k <= 0:
            return
        if len(literals) < k:
            self.clauses.append([])
            return
        prev = []
        for x in literals:
            cur = []
            for j in range(min(k, len(prev)+1)):
                self.nv += 1
                z = self.nv
                cur.append(z)
                self.clauses.append([-z, x] + prev[j:j+1])
                if j:
                    self.clauses.append([-z, prev[j-1]])
            prev = cur
        self.clauses.append([prev[-1]])


def compress(src, dst):
    with src.open('rb') as inp, dst.open('wb') as raw:
        with gzip.GzipFile(filename='', fileobj=raw, mode='wb', compresslevel=5, mtime=0) as out:
            shutil.copyfileobj(inp, out)


def emit(name, case, f):
    if [] in f.clauses:
        # Encode false with opposite units so CaDiCaL emits an explicit empty addition.
        f.nv += 1
        f.clauses = [c for c in f.clauses if c] + [[f.nv], [-f.nv]]
    dest = DATA / name
    if not CHECK:
        dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=None if CHECK else dest) as tmp:
        cnf, proof = [Path(tmp)/s for s in ('input.cnf', 'proof.lrat')]
        with cnf.open('w') as out:
            print('p cnf', f.nv, len(f.clauses), file=out)
            for row in f.clauses:
                print(*row, 0, file=out)
        digest = hashlib.sha256(cnf.read_bytes()).hexdigest()
        meta = dest/'case.json'
        if CHECK:
            record = RECORDS[name]
            assert record['cnf_sha256'] == digest, name
            assert record['parameters'] == json.loads(json.dumps(case)), name
            assert name not in SEEN, name
            SEEN.add(name)
            return
        if not REGENERATE and meta.exists() and json.loads(meta.read_text())['cnf_sha256'] == digest:
            return
        r = subprocess.run(['cadical', '-q', '--lrat', '--no-binary', cnf, proof],
                           stdout=subprocess.DEVNULL)
        assert r.returncode == 20, (name, r.returncode)
        subprocess.run([HERE/'verify_lrat', cnf, proof], check=True, stdout=subprocess.DEVNULL)
        compress(cnf, dest/'input.cnf.gz')
        compress(proof, dest/'proof.lrat.gz')
        meta.write_text(json.dumps(dict(case=name, parameters=case, variables=f.nv,
            clauses=len(f.clauses), proof_lines=sum(1 for _ in proof.open('rb')),
            cnf_sha256=digest, lrat_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),
            gzip_sha256={s:hashlib.sha256((dest/s).read_bytes()).hexdigest()
                         for s in ('input.cnf.gz','proof.lrat.gz')},
            solver_exit=r.returncode, status='PASS'), indent=2)+'\n')
        print(name, 'PASS', flush=True)


def seven():
    pts = grid(7, 2)
    bad = moves(7, 2)
    patterns = [()]
    for p in pts:
        patterns.extend([s+(p,) for s in patterns if all(gap(p,q,7) not in bad for q in s)])
    left = {s for s in patterns if len(s)>=3}
    i = 0
    bad = moves(7,3)
    while left:
        s = min(left, key=lambda s:(len(s),s))
        for u, sign, swap in product(range(1,7), (-1,1), (False,True)):
            shape = [(u*y,sign*u*z) if not swap else (sign*u*z,u*y) for y,z in s]
            for a,b in pts:
                left.discard(tuple(sorted(((y+a)%7,(z+b)%7) for y,z in shape)))
        fixed = [(0,*q) for q in s]
        candidates = [p for p in grid(7,3) if p[0] and all(gap(p,q,7) not in bad for q in fixed)]
        f = Formula(candidates,7,bad)
        for x in range(1,7):
            row = [-v for p,v in f.ids.items() if p[0]==x]
            f.at_least(row,len(row)-len(s))
        f.at_least(list(f.ids.values()),20-len(s))
        emit(f'n7-{i:02}',s,f)
        i += 1


def triples(keys, transforms):
    left = set(combinations(sorted(keys),3))
    while left:
        s = min(left)
        yield s
        for t in transforms:
            left.discard(tuple(sorted(t[p] for p in s)))


def occupied_case(name, n, bad, groups, holes):
    occupied = sorted(set(groups)-set(holes))
    # Kernel translations can move the chosen point in this class to its first cell.
    anchor = groups[occupied[0]][0]
    pts = [p for k in occupied[1:] for p in groups[k] if gap(p,anchor,n) not in bad]
    f = Formula(pts,n,bad)
    for k in occupied[1:]:
        f.clauses.append([f.ids[p] for p in groups[k] if p in f.ids])
    emit(name,holes,f)


def eight():
    def key(p):
        return min(tuple(x%4 for x in p),tuple((x+2)%4 for x in p))
    groups = {}
    for p in grid(8,3):
        groups.setdefault(key(p),[]).append(p)
    bad = moves(8,3)
    assert len(groups)==32 and all(gap(p,q,8) in bad for g in groups.values() for p,q in combinations(g,2))
    transforms = [{p:key([s*p[j]+a for j,s,a in zip(perm,sign,tr)]) for p in groups}
                  for perm in permutations(range(3)) for sign in product((-1,1),repeat=3) for tr in groups]
    for i,h in enumerate(triples(groups,transforms)):
        occupied_case(f'n8-{i:02}',8,bad,groups,h)


def periods():
    low = grid(5,2)
    groups = {k:[p for p in grid(25,2) if tuple(x%5 for x in p)==k] for k in low}
    remaining = {p for p in grid(25,3) if {min(x%5,-x%5) for x in p}>={1,2}}
    direct = []
    matrices = {}
    while remaining:
        v = min(remaining)
        for perm in permutations(v):
            for sign in product((-1,1), repeat=3):
                for u in range(25):
                    if u%5:
                        remaining.discard(tuple(s*u*x%25 for x,s in zip(perm,sign)))
        k = next(i for i,x in enumerate(v) if x%5)
        def project(p):
            return tuple((x-p[k]*pow(v[k],-1,25)*a)%25 for j,(x,a) in enumerate(zip(p,v)) if j!=k)
        bad = {project(p) for p in moves(25,3)}
        assert (0,0) not in bad and all(gap(p,q,25) in bad for g in groups.values() for p,q in combinations(g,2))
        # Find an invertible image of the eight slope-two directions.
        axes = sorted(p for p in bad if any(x%5 for x in p))
        matrix = next(((a,b,c,d) for a,b in axes for c,d in axes if (a*d-b*c)%5
            and all(((a+j*c)%25,(b+j*d)%25) in bad for j in range(-3,4))),None)
        if matrix:
            a,b,c,d = matrix
            assert all(((t*(a*x+c*y))%25,(t*(b*x+d*y))%25) in bad
                       for x,y in [(0,1),*[(1,s) for s in range(-3,4)]] for t in range(1,25))
            matrices[str(v)] = matrix
        else:
            direct.append((v,bad))
    assert len(matrices)==16 and len(direct)==7
    embedded = json.dumps(matrices,indent=2)+'\n'
    if CHECK:
        assert embedded == (HERE/'embeddings.json').read_text()
    else:
        (HERE/'embeddings.json').write_text(embedded)
    slope = {(x,y) for x,y in grid(25,2) if (x or y) and (x==0 or any((y-j*x)%25==0 for j in range(-3,4)))}
    for label,bad,signs in [('slope25',slope,(-1,1)),*[
            ('period25-'+'-'.join(map(str,v)),bad,(1,)) for v,bad in direct]]:
        transforms = [{(x,y):((u*x+a)%5,(s*u*y+b)%5) for x,y in low}
                      for a,b in low for u in range(1,5) for s in signs]
        holes = list(triples(low,transforms))
        assert len(holes)==(16 if len(signs)==2 else 26)
        for i,h in enumerate(holes):
            occupied_case(f'{label}-{i:02}',25,bad,groups,h)


if __name__=='__main__':
    if not __debug__:
        sys.exit("assertions must be enabled")
    for group in sys.argv[1:] or ['seven','eight','periods','ten']:
        if group=='ten':
            from ten import ten
            ten(emit)
        else:
            {'seven':seven,'eight':eight,'periods':periods}[group]()

    if CHECK and not sys.argv[1:]:
        from verify_all import expected
        assert SEEN == expected
        print(len(SEEN), "regenerated formulas match the archived inputs")
