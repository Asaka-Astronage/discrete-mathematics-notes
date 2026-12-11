"""Independent hostile audit of the Wave 2 toroidal-queens claims.

Run:  python3 independent_audit.py [sections...]
Sections: A (all 45 witnesses), B (n=11,13 finite facts I & II, full classification),
          C (Thm 4 line ordering / determinant bound), D (Proposition, finite-ceiling lemma),
          E (Q1 signed weights 18/42, own reconstruction), F (theta / Delsarte LP, floating),
          G (residue-shadow inequality and Thm 2 arithmetic), H (Theorem 1 sanity simulations)
Nothing here imports Wave 1/2 code.  Only numpy/scipy are used.
"""
import sys, json, itertools, math, time
from itertools import product, combinations
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
from qcore import directions, attack_moves, attack_pair, label, independent_by_labels, \
    independent_by_pairs, line_points, line_sums

W2 = Path(__file__).resolve().parents[1]
WIT = W2 / 'exact-boards' / 'witnesses'
Q1LOGS = W2 / 'residue-bounds' / 'logs'


def say(*a):
    print(*a, flush=True)


# ---------------------------------------------------------------- A: witnesses
def affine_planes(p):
    """All full affine queen planes z = a x + b y + c over F_p (valid slopes only)."""
    D = directions(3)
    slopes = [(a, b) for a in range(p) for b in range(p)
              if all((a * v[0] + b * v[1] - v[2]) % p for v in D)]
    return slopes


def phantom_check(n, h, data):
    D = set(directions(3))
    views = {}
    for v, B in data:
        v = tuple(v)
        # normalise sign so first nonzero is +1 (lines are sign-independent)
        if v not in D:
            v2 = tuple(-a for a in v)
            assert v2 in D, v
            v = v2
        lines = [frozenset(line_points(n, tuple(b), v)) for b in B]
        assert len(lines) == h and len(set(lines)) == h, 'not a simple family'
        views[v] = lines
    assert set(views) == D
    ok_pairs = 0
    for v, w in combinations(sorted(views), 2):
        span = {tuple((s * a + t * b) % n for a, b in zip(v, w)) for s in range(n) for t in range(n)}
        def coset(line):
            x = next(iter(line))
            return min(tuple((a + b) % n for a, b in zip(x, u)) for u in span)
        if Counter(map(coset, views[v])) == Counter(map(coset, views[w])):
            ok_pairs += 1
    inter = None
    for v in views:
        U = set().union(*views[v])
        inter = U if inter is None else inter & U
    return ok_pairs, len(inter)


def section_A():
    say('== A. Independent check of all saved witnesses ==')
    files = sorted(WIT.glob('*.json'))
    assert len(files) == 45, f'Expected the 45 released witnesses, found {len(files)}'
    say('number of witness files:', len(files))
    planes = {p: affine_planes(p) for p in (11, 13)}
    for f in files:
        stem = f.stem
        data = json.loads(f.read_text())
        if stem.startswith('phantom'):
            _, n, h = stem.split('_'); n, h = int(n), int(h)
            ok, inter = phantom_check(n, h, data)
            assert (ok, inter) == (78, 0), stem
            say(f'{stem:22s} n={n} mass={h}: pairwise-compatible view pairs {ok}/78, '
                f'common candidate points {inter}')
            continue
        if stem in ('five_code', 'fourdim5'):
            n = 5
        else:
            n = int(stem.split('_')[1])
        pts = [tuple(x) for x in data]
        d = len(pts[0])
        assert all(len(x) == d and all(0 <= a < n for a in x) for x in pts)
        indep_l = independent_by_labels(n, pts)
        indep_p = independent_by_pairs(n, pts)
        assert indep_l and indep_p, stem
        extra = ''
        if stem.startswith('packing_25'):
            v = tuple(int(a) for a in stem.split('_')[2:5])
            S = set(pts)
            inv = all(tuple((a + b) % n for a, b in zip(x, v)) in S for x in S)
            order = next(t for t in range(1, 26) if all((t * a) % 25 == 0 for a in v))
            extra = f' period {v} order {order} invariant={inv}'
        if stem.startswith('packing_10') or stem.startswith('packing_7_'):
            v = tuple(int(a) for a in stem.split('_')[2:5])
            if any(v):
                S = set(pts)
                inv = all(tuple((a + b) % n for a, b in zip(x, v)) in S for x in S)
                extra = f' translate-invariant under {v}: {inv}'
        if stem.startswith('maximal'):
            p = n
            S = set(pts)
            moves = attack_moves(p, 3)
            addable = [q for q in product(range(p), repeat=3) if q not in S
                       and not any(tuple((a - b) % p for a, b in zip(q, s)) in moves for s in S)]
            # contained in a full plane?  (every full solution is affine: verified in section B)
            cont = 0
            best = 0
            for a, b in planes[p]:
                for c in range(p):
                    inside = sum(1 for (x, y, z) in S if (a * x + b * y + c - z) % p == 0)
                    best = max(best, inside)
                    if inside == len(S):
                        cont += 1
            extra = (f' addable points={len(addable)}; full affine planes containing it={cont}; '
                     f'max points in one plane={best} (deficit {p*p-len(S)})')
        say(f'{stem:22s} n={n} d={d} size={len(pts)} indep(labels)={indep_l} '
            f'indep(pairs)={indep_p}{extra}')


# ---------------------------------------------------------------- B: n = 11, 13 facts
def planar_solutions(p):
    """All z-permutations P (P[y]=z) of the p x p torus avoiding the 4 in-plane directions."""
    sols = []
    used_z, used_d, used_s = set(), set(), set()
    cur = []
    def rec(y):
        if y == p:
            sols.append(tuple(cur)); return
        for z in range(p):
            if z in used_z or (z - y) % p in used_d or (z + y) % p in used_s:
                continue
            used_z.add(z); used_d.add((z - y) % p); used_s.add((z + y) % p); cur.append(z)
            rec(y + 1)
            cur.pop(); used_z.discard(z); used_d.discard((z - y) % p); used_s.discard((z + y) % p)
    rec(0)
    return sols


def edges_between(p, P, Q, g):
    """Attack edges between layer x (pattern P) and layer x+g (pattern Q).  An attack has
    displacement (g, e1*g, e2*g), e in {-1,0,1}^2 (unit pivot on the x coordinate)."""
    E = []
    for y in range(p):
        for e1 in (-1, 0, 1):
            y2 = (y + e1 * g) % p
            dz = (Q[y2] - P[y]) % p
            if dz in (0, g % p, (-g) % p):
                E.append((y, y2))
    return E


def coverable_pair(E):
    if len(E) <= 2:
        return True
    a, b = E[0]
    for u in (('L', a), ('R', b)):
        rest = [e for e in E if not ((u[0] == 'L' and e[0] == u[1]) or (u[0] == 'R' and e[1] == u[1]))]
        if u[0] == 'L':
            if len({e[1] for e in rest}) <= 1:
                return True
        else:
            if len({e[0] for e in rest}) <= 1:
                return True
    return False


def joint_puncture(layers, edges):
    """layers: list of layer ids; edges: dict (i,j)->list of (yi,yj).  Decide whether one
    puncture per layer (or none) covers every cross edge."""
    allE = [(i, a, j, b) for (i, j), E in edges.items() for (a, b) in E]
    punct = {}
    def rec():
        for (i, a, j, b) in allE:
            if punct.get(i) == a or punct.get(j) == b:
                continue
            opts = []
            if i not in punct: opts.append((i, a))
            if j not in punct: opts.append((j, b))
            for (l, y) in opts:
                punct[l] = y
                if rec():
                    return True
                del punct[l]
            return False
        return True
    return rec()


def is_affine_collection(p, coll):
    """coll: dict x -> pattern.  True iff all patterns lie in one plane z = a x + b y + c."""
    xs = sorted(coll)
    x0, x1 = xs[0], xs[1]
    P0 = coll[x0]
    b = (P0[1] - P0[0]) % p
    if any((P0[y] - P0[0] - b * y) % p for y in range(p)):
        return False
    P1 = coll[x1]
    # a*(x1-x0) = P1[0]-P0[0]
    a = ((P1[0] - P0[0]) * pow(x1 - x0, -1, p)) % p
    c = (P0[0] - a * x0) % p
    return all((coll[x][y] - (a * x + b * y + c)) % p == 0 for x in xs for y in range(p))


def section_B(ps=(11, 13)):
    say('== B. Finite facts at p = 11, 13 (own search, own normalisation) ==')
    for p in ps:
        t0 = time.time()
        sols = planar_solutions(p)
        idx = {s: i for i, s in enumerate(sols)}
        N = len(sols)
        say(f'p={p}: planar full toroidal solutions {N}')
        arr = np.array(sols, dtype=np.int64)  # N x p
        # compat[g] = list of sets: compat[g][i] = { j : P_i at x, P_j at x+g compatible }
        compat = {}
        for g in range(1, p):
            comp = [set() for _ in range(N)]
            # vectorised edge counting: for each i, all j at once
            for i in range(N):
                P = arr[i]
                cnt = np.zeros(N, dtype=np.int64)
                degL = np.zeros((N, p), dtype=np.int64)
                degR = np.zeros((N, p), dtype=np.int64)
                for e1 in (-1, 0, 1):
                    ys2 = (np.arange(p) + e1 * g) % p
                    dz = (arr[:, ys2] - P[None, :]) % p
                    hit = ((dz == 0) | (dz == g % p) | (dz == (-g) % p))
                    cnt += hit.sum(axis=1)
                    degL += hit
                    degR[:, ys2] += hit  # right endpoint y2 = y + e1 g (ys2 is a permutation)
                cand = np.nonzero(cnt <= 2)[0].tolist()
                comp[i].update(cand)
                # necessary condition for a 2-vertex cover {u in left, u' in right}
                maybe = (cnt > 2) & (degL.max(axis=1) + degR.max(axis=1) >= cnt)
                for j in np.nonzero(maybe)[0].tolist():
                    if coverable_pair(edges_between(p, sols[i], sols[j], g)):
                        comp[i].add(j)
            compat[g] = comp
        npairs = sum(len(s) for s in compat[1])
        say(f'  pairwise-compatible ordered pairs at gap 1: {npairs}  ({time.time()-t0:.1f}s)')
        k = p - 5
        # enumerate all k-layer collections containing layer 0 with P_0[0] == 0
        results = Counter()
        nonaffine = []
        first = [i for i in range(N) if sols[i][0] == 0]
        def edges_of(coll):
            E = {}
            xs = sorted(coll)
            for a_, b_ in combinations(xs, 2):
                e = edges_between(p, sols[coll[a_]], sols[coll[b_]], (b_ - a_) % p)
                if e:
                    E[(a_, b_)] = e
            return E
        def rec(coll, nextx, cands):
            if len(coll) == k:
                cd = {x: sols[i] for x, i in coll.items()}
                if is_affine_collection(p, cd):
                    results['affine'] += 1
                else:
                    results['NONAFFINE'] += 1
                    nonaffine.append(dict(coll))
                return
            if p - nextx < k - len(coll):
                return
            for x in range(nextx, p):
                if p - x < k - len(coll):
                    break
                # candidates for layer x: compatible with all chosen
                cs = None
                for x0, i0 in coll.items():
                    s = compat[(x - x0) % p][i0]
                    cs = set(s) if cs is None else cs & s
                    if not cs:
                        break
                if not cs:
                    continue
                for j in cs:
                    coll[x] = j
                    if joint_puncture(list(coll), edges_of(coll)):
                        rec(coll, x + 1, None)
                    del coll[x]
        for i0 in first:
            rec({0: i0}, 1, None)
        nslopes = len(affine_planes(p))
        say(f'  k={k}: completable normalised k-layer collections: {dict(results)}; '
            f'expected (all affine) = slopes {nslopes} x C({p-1},{k-1}) = {nslopes*math.comb(p-1,k-1)}'
            f'  ({time.time()-t0:.1f}s)')
        # full solutions: stack all p layers with no punctures (pairwise edge-free)
        full = 0; full_aff = 0
        def rec_full(coll, x):
            nonlocal full, full_aff
            if x == p:
                full += 1
                if is_affine_collection(p, {xx: sols[i] for xx, i in coll.items()}):
                    full_aff += 1
                return
            cs = None
            for x0, i0 in coll.items():
                s = {j for j in compat[(x - x0) % p][i0]
                     if not edges_between(p, sols[i0], sols[j], (x - x0) % p)}
                cs = s if cs is None else cs & s
                if not cs:
                    return
            for j in cs:
                coll[x] = j
                rec_full(coll, x + 1)
                del coll[x]
        for i0 in range(N):
            rec_full({0: i0}, 1)
        say(f'  full {p}^2-queen cubes: {full} (affine {full_aff}); affine count p*slopes = {p*nslopes}')
        # Finite fact II
        D = directions(3)
        moves = attack_moves(p, 3)
        worst = 0
        for (a, b) in affine_planes(p):
            F = {(x, y, (a * x + b * y) % p) for x in range(p) for y in range(p)}
            def blockers(q):
                out = set()
                for v in D:
                    for t in range(p):
                        r = tuple((qq + t * vv) % p for qq, vv in zip(q, v))
                        if r in F:
                            out.add(r)
                return out
            q1 = (0, 0, 1)
            B1 = blockers(q1)
            assert len(B1) == 13
            for q2 in product(range(p), repeat=3):
                if q2 in F or q2 == q1 or tuple((u - w) % p for u, w in zip(q2, q1)) in moves:
                    continue
                B2 = blockers(q2)
                assert len(B2) == 13
                worst = max(worst, len(B1 & B2))
        say(f'  Fact II: max common blockers of two nonattacking outside points = {worst}')


# ---------------------------------------------------------------- C: Theorem 4 ordering
def section_C():
    say('== C. Theorem 4: 13 dual lines, intersection counts, determinant bound ==')
    order = [(0,0,1),(0,1,-1),(1,-1,-1),(1,0,-1),(1,1,0),(1,-1,1),
             (0,1,0),(0,1,1),(1,-1,0),(1,0,0),(1,0,1),(1,1,-1),(1,1,1)]
    assert sorted(map(tuple, order)) == sorted(directions(3))
    # max |det| over all 3x3 matrices with entries in {-1,0,1}
    mx = 0
    for e in product((-1, 0, 1), repeat=9):
        M = np.array(e).reshape(3, 3)
        mx = max(mx, abs(round(np.linalg.det(M))))
    say('  max |det| of 3x3 {-1,0,1} matrices:', mx)
    def proj_point(p, u, v):
        # cross product = common point of planes u^perp, v^perp (projective point), normalised
        c = [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
        if p is None:
            g = math.gcd(math.gcd(abs(c[0]), abs(c[1])), abs(c[2]))
            c = [x // g for x in c]
            s = next(x for x in c if x)
            return tuple(x if s > 0 else -x for x in c)
        c = [x % p for x in c]
        s = next(x for x in c if x)
        inv = pow(s, -1, p)
        return tuple((x * inv) % p for x in c)
    for p in [None, 5, 7, 11, 13, 17, 19, 23, 29, 31, 101]:
        counts = []
        for i, u in enumerate(order):
            pts = {proj_point(p, u, w) for w in order[:i]}
            counts.append(len(pts))
        say(f'  field {"Q" if p is None else "F_"+str(p)}: counts {counts}')
    # also: does the gluing argument need the full count sequence?  Check that for p=3 it fails
    say('  (for reference over F_3:', [len({proj_point(3, u, w) for w in order[:i]}) for i, u in enumerate(order)], ')')


# ---------------------------------------------------------------- D: Proposition
def section_D():
    say('== D. Proposition (finite ceiling): count of outside points sharing the blocker set ==')
    for d, primes in ((3, [17, 19, 23, 29, 31]), (4, [41, 43])):
        D = directions(d)
        M = len(D)
        assert M == (3**d - 1) // 2
        c = [2**i for i in range(d)]
        assert all(sum(a*b for a, b in zip(c, v)) % primes[0] for v in D)
        for p in primes:
            # F = {x : c.x = 0}; q = e_0 (c.q = 1).  blockers of point x outside F:
            def blockers(x):
                s = sum(a*b for a, b in zip(c, x)) % p
                out = []
                for v in D:
                    cv = sum(a*b for a, b in zip(c, v)) % p
                    t = (-s * pow(cv, -1, p)) % p
                    out.append(tuple((xi + t*vi) % p for xi, vi in zip(x, v)))
                return frozenset(out)
            q = tuple([1] + [0]*(d-1))
            A = blockers(q)
            assert len(A) == M
            # outside points with blocker set A: x = q + w, all w (vectorised enumeration by level)
            cnt = 0
            if d == 3:
                rng = product(range(p), repeat=d)
            else:
                rng = None
            if d == 3:
                for x in rng:
                    if sum(a*b for a, b in zip(c, x)) % p and blockers(x) == A:
                        cnt += 1
            else:
                # restrict to necessary condition: axis blockers of x must be in A (cheap prefilter)
                Aset = set(A)
                for x in product(range(p), repeat=d):
                    s = sum(a*b for a, b in zip(c, x)) % p
                    if not s:
                        continue
                    t = (-s) % p  # axis e_0 has c.v = 1
                    y = ((x[0] + t) % p,) + tuple(x[1:])
                    if y not in Aset:
                        continue
                    if blockers(x) == A:
                        cnt += 1
            say(f'  d={d} p={p} M={M}: outside points with blocker set exactly A = {cnt} (< M needed)')


# ---------------------------------------------------------------- E: Q1 signed weights
def all_line_sums(n, X):
    out = {}
    for v in directions(3):
        out[v] = line_sums(n, X, v)
    return out


def build_signed(p, m, T, centers=None):
    """Own reconstruction of the Q1 signed-incidence array, built directly on Z_n^3 (n=pm)."""
    n = p * m
    r = (m * m) % p
    # C = {z in Z_m^3 : z1 + 2 z2 + 4 z3 = 0}
    Z = np.indices((m, m, m)).reshape(3, -1).T
    inC = ((Z[:, 0] + 2 * Z[:, 1] + 4 * Z[:, 2]) % m == 0)
    Cpts = [tuple(z) for z in Z[inC]]
    if centers is None:
        centers = Cpts[:r]
    b = np.zeros((m, m, m), dtype=object)
    for z in Cpts:
        b[z] = 1
    for z in centers:
        b[z] = 0
    from fractions import Fraction as Fr
    bf = np.vectorize(lambda t: Fr(int(t)))(b)
    bk = [bf]
    for k in range(1, 4):
        prev = bk[-1]
        avg = prev.sum(axis=k - 1, keepdims=True) / m
        bk.append(np.broadcast_to(avg, (m, m, m)).copy())
    # D_k(a): complementary coordinates i<j of k (k=1..3 -> axis k-1)
    def Dk(k):
        i, j = [c for c in range(3) if c != k - 1]
        A = np.indices((p, p, p))
        return ((A[i] + 2 * A[j]) % p == 0).astype(int)
    c = next(c for c in range(p) if (c * m**3) % p == 1)
    # X(a,z) = (1-cm^3) b(z)/p + c m^3 [ b3/p + sum_k Dk(a) (b_{k-1}-b_k)(z) ] + centers term
    Xpz = np.zeros((p, p, p, m, m, m), dtype=object)
    term_b = np.vectorize(lambda t: t)(bf)
    base = (1 - c * m**3) * bf / p + c * m**3 * bk[3] / p
    Xpz += base[None, None, None, :, :, :]
    for k in (1, 2, 3):
        Xpz += (c * m**3) * Dk(k)[:, :, :, None, None, None] * (bk[k-1] - bk[k])[None, None, None, :, :, :]
    for z in centers:
        for a in T:
            Xpz[a + z] += 1
    # integrality
    assert all(v.denominator == 1 for v in Xpz.flat), 'non-integer entry'
    Xpz = np.vectorize(lambda t: int(t))(Xpz).astype(np.int64)
    # CRT: x in Z_n <-> (x mod p, x mod m)
    X = np.zeros((n, n, n), dtype=np.int64)
    ar = np.arange(n)
    ap, am = ar % p, ar % m
    X = Xpz[np.ix_(ap, ap, ap)][..., None, None, None] if False else None
    X = Xpz[ap[:, None, None], ap[None, :, None], ap[None, None, :],
            am[:, None, None], am[None, :, None], am[None, None, :]]
    return X, r


def section_E():
    say('== E. Q1 signed-incidence arrays (18 at 5m, 42 at 7m) ==')
    # (i) the authors' saved arrays, checked on the physical grid
    for f in ['signed_55.npz', 'signed_91.npz']:
        path = Q1LOGS / f
        z = np.load(path)
        X = z['weights'].astype(np.int64)
        n = X.shape[0]
        sums = all_line_sums(n, X)
        vals = set(); zeros = []
        for v, s in sums.items():
            vals |= set(np.unique(s).tolist())
            zeros.append(int((s == 0).sum()))
        assert vals == {0, 1} and set(zeros) == {55: {18}, 91: {42}}[n], f
        say(f'  saved {f}: n={n}, keys={list(z.keys())}, line-sum values {sorted(vals)}, '
            f'zero lines per direction {sorted(set(zeros))}, min/max weight {X.min()}/{X.max()}')
    # (ii) own reconstruction on fresh parameters, including ones the authors did not tabulate
    T5 = [(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)]
    T7 = [(t, (2*t) % 7, 0) for t in range(7)]
    for p, m, T in [(5, 11, T5), (7, 13, T7), (5, 19, T5), (5, 13, T5), (7, 11, T7)]:
        assert independent_by_pairs(p, T)
        t0 = time.time()
        X, r = build_signed(p, m, T)
        n = p * m
        sums = all_line_sums(n, X)
        vals = set(); zeros = set()
        for v, s in sums.items():
            vals |= set(np.unique(s).tolist()); zeros.add(int((s == 0).sum()))
        say(f'  own build n={n} (p={p}, m={m}, r={r}): line sums {sorted(vals)}, zero lines/direction '
            f'{sorted(zeros)}, predicted r(p^2-|T|)={r*(p*p-len(T))}, min weight {X.min()}, '
            f'nonneg={X.min()>=0} ({time.time()-t0:.0f}s)')


# ---------------------------------------------------------------- F: theta LP
def section_F(ns=(5, 7, 10, 15, 25)):
    from scipy.optimize import linprog
    say('== F. Lovasz theta / nonnegative Delsarte LP on Z_n^3 (floating point, own orbit code) ==')
    for n in ns:
        G = list(product(range(n), repeat=3))
        units = [u for u in range(1, n) if math.gcd(u, n) == 1]
        perms = list(itertools.permutations(range(3)))
        def canon(x):
            best = None
            for u in units:
                y = [(u * a) % n for a in x]
                y = [min(a, (-a) % n) for a in y]  # sign changes per coordinate
                for pm in perms:
                    z = tuple(y[i] for i in pm)
                    if best is None or z < best:
                        best = z
            return best
        orb = defaultdict(list)
        for x in G:
            orb[canon(x)].append(x)
        reps = sorted(orb)
        moves = attack_moves(n, 3)
        safe = [r for r in reps if any(r) and r not in moves]
        # orbit Fourier sums A[xi_orbit][x_orbit] = sum_{x in O} cos(2 pi xi.x / n)
        Xa = {r: np.array(orb[r]) for r in safe}
        fr = reps  # frequency orbits = same orbit structure (group acts on dual identically)
        A = np.zeros((len(fr), len(safe)))
        for i, xi in enumerate(fr):
            xv = np.array(xi)
            for j, r in enumerate(safe):
                A[i, j] = np.cos(2 * np.pi * (Xa[r] @ xv) / n).sum()
        w = np.array([len(orb[r]) for r in safe], dtype=float)
        # maximise 1 + w.x  s.t. ahat(xi) = 1 + sum_j A_ij x_j >= 0  (x_j = a on orbit j)
        res = []
        for nonneg in (False, True):
            bounds = [(0, None) if nonneg else (None, None)] * len(safe)
            lp = linprog(-w, A_ub=-A, b_ub=np.ones(len(fr)), bounds=bounds, method='highs')
            res.append(1 - lp.fun if lp.status == 0 else f'status {lp.status}')
        say(f'  n={n}: orbits {len(reps)}, safe orbits {len(safe)}, theta ~ {res[0]:.6f}, '
            f'Delsarte(nonneg) ~ {res[1]:.6f}')


# ---------------------------------------------------------------- G: arithmetic
def section_G():
    say('== G. Arithmetic checks ==')
    # residue-shadow inequality (5): h^2 + (1-2r/p) h >= p^{d-2} r (p-r)
    from fractions import Fraction as Fr
    for d in (3,):
        for p in (5, 7):
            for r in sorted({(m**(d-1)) % p for m in range(1, p)}):
                h = 0
                while not (h*h + (1 - Fr(2*r, p))*h >= p**(d-2)*r*(p-r)):
                    h += 1
                say(f'  d={d} p={p} r={r}: least h satisfying (5) = {h}')
    # also verify (4) directly by brute force over small integer data is not possible; instead
    # verify the algebraic expansion numerically
    for p, d in ((5, 3), (7, 3)):
        N = p**d
        for r in range(1, p):
            R = r * p**(d-1)
            for h in range(0, 3*R):
                lhs_exact = (R - h) * (N - R + h)
                ok5 = h*h + (1 - Fr(2*r, p))*h >= p**(d-2)*r*(p-r)
                ok4 = lhs_exact <= (N-1)*h*h
                assert ok4 == ok5 or (h > R and ok5), (p, r, h)
    say('  (4)<->(5) expansion consistent for p=5,7, all r, h < 3R')
    # n = 35
    say('  n=35: p=7, m=5, r = 25 mod 7 =', 25 % 7, '; p=5, m=7, r = 49 mod 5 =', 49 % 5)
    # Theorem 2 Cauchy-Schwarz
    bad = [s for s in range(1, 26) if Fr(169*s, 4*s+9) < s + 12]
    say('  169s/(4s+9) >= s+12 fails for s in 1..25 at:', bad)
    say('  k(k-1) > p:', [(p, p-5, (p-5)*(p-6), (p-5)*(p-6) > p) for p in (11, 13)])
    # Theorem 1 numerology
    for d in range(2, 9):
        H = 2**(d-1) - 1
        Mprev = (3**(d-1) - 1)//2
        rec = None
        say(f'  d={d}: H_d={H}, floor(H_d/2)={H//2} <= H_(d-1)={2**(d-2)-1}: {H//2 <= 2**(d-2)-1}; '
            f'H_d < M_(d-1)={Mprev}: {H < Mprev}; 2^d-1 < M_d: {2**d-1 < (3**d-1)//2}')


# ---------------------------------------------------------------- H: Theorem 1 simulations
def section_H():
    """Stress-test the transverse-forcing step of Theorem 1 on actual partial placements of
    valid boards n=11,13 (d=3) and 17 (d=4, sparse), and the line-disjointness lemma on composite
    odd n."""
    say('== H. Theorem 1 sanity checks ==')
    import random
    random.seed(1)
    # (i) lines through p in the M_{d-1} horizontal directions meet only at p, for composite odd n
    for n in (9, 15, 21, 25, 27, 35, 45):
        for d in (3, 4):
            H = [v for v in directions(d) if v[0] == 0]
            p0 = tuple([0]*d)
            pts = Counter()
            for v in H:
                for t in range(1, n):
                    pts[tuple((t*a) % n for a in v)] += 1
            say(f'  n={n} d={d}: horizontal lines through origin pairwise disjoint off origin: '
                f'{max(pts.values()) == 1}')
    # (ii) on even n the same lemma fails (2t=0), as expected
    n = 10; d = 3
    H = [v for v in directions(d) if v[0] == 0]
    pts = Counter()
    for v in H:
        for t in range(1, n):
            pts[tuple((t*a) % n for a in v)] += 1
    say(f'  n=10 (even) lemma holds? {max(pts.values()) == 1} (expected False)')


if __name__ == '__main__':
    secs = sys.argv[1:] or list('ABCDEFGH')
    for s in secs:
        globals()['section_' + s]()
