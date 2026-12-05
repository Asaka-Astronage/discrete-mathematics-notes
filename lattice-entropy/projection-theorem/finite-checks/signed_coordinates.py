import numpy as np, math, sys
rng = np.random.default_rng(11)

def H(w, *cols):
    if not cols: return 0.0
    # Pack bounded coordinates injectively. Use tuple grouping for wide supports.
    widths = [int(col.max()) - int(col.min()) + 1 for col in cols]
    if math.prod(widths) <= 3_000_000:
        labels = np.zeros(len(w), dtype=np.int64)
        for col, width in zip(cols, widths):
            labels *= width
            labels += col - col.min()
        q = np.bincount(labels, weights=w)
    else:
        _, labels = np.unique(np.stack(cols, axis=1), axis=0, return_inverse=True)
        q = np.bincount(labels.ravel(), weights=w)
    positive = q[q > 0]
    return float(-(positive * np.log(positive)).sum())

def CMI(w, A, B, C=()):
    return H(w, A, *C) + H(w, B, *C) - H(w, A, B, *C) - H(w, *C)

def normd(p):
    s = sum(p.values()); return {k: v / s for k, v in p.items() if v > 0}
def H1(p):
    v = np.array(list(p.values())); v = v[v > 0]; return float(-(v * np.log(v)).sum())
def conv(p, q, s=1):
    r = {}
    for x, u in p.items():
        for y, v in q.items():
            r[x + s * y] = r.get(x + s * y, 0) + u * v
    return r
def neg(p): return {-k: v for k, v in p.items()}
def rd(p, q): return H1(conv(p, q, -1)) - H1(p) / 2 - H1(q) / 2

def four(p1, p2):
    x1, w1 = map(np.array, zip(*sorted(p1.items()))); x2, w2 = map(np.array, zip(*sorted(p2.items())))
    X1, X2, Y1, Y2 = [g.ravel() for g in np.meshgrid(x1, x2, x1, x2, indexing='ij')]
    W = np.einsum('i,j,k,l->ijkl', w1, w2, w1, w2).ravel()
    return W, X1, X2, Y1, Y2

def allq(p1, p2, lam=1):
    W, X1, X2, Y1, Y2 = four(p1, p2)
    a, b, c, d = X1 + X2, X1 - X2, Y1 + Y2, Y1 - Y2
    P, Q, Z, S = b + d, b - d, a - c, a + c
    J1 = CMI(W, Z, Q, (P,)); J2 = CMI(W, Z, P, (Q,)); J3 = CMI(W, P, Q, (Z,))
    J1p = CMI(W, S, P, (Q,)); J2p = CMI(W, S, Q, (P,)); J3p = CMI(W, S, Z, (P,))
    K1 = CMI(W, P, Q, (S,))
    pi = np.mod(P, 2 * lam)
    m = CMI(W, P, Q, (pi,)); y = CMI(W, Z, Q, (pi,)); x = CMI(W, Z, P, (pi,))
    pis = np.mod(S, 2 * lam)
    mp = CMI(W, S, Z, (pis,)); yp = CMI(W, S, P, (pis,))
    k = rd(p1, p2); km = rd(p1, neg(p2))
    d11 = rd(p1, p1); d22 = rd(p2, p2); d11m = rd(p1, neg(p1)); d22m = rd(p2, neg(p2))
    bd = conv(p1, p2, -1); dbb = rd(bd, bd); dbmb = rd(bd, neg(bd))
    D1 = conv(p1, p1, -1); D2 = conv(p2, p2, -1); dD = rd(D1, D2)
    return dict(J1=J1, J2=J2, J3=J3, J1p=J1p, J2p=J2p, J3p=J3p, K1=K1, m=m, x=x, y=y, mp=mp, yp=yp,
                k=k, km=km, d11=d11, d22=d22, d11m=d11m, d22m=d22m, dbb=dbb, dbmb=dbmb, dD=dD)

def dkb(p1, p2, lam=1, f=None):
    x1, w1 = map(np.array, zip(*sorted(p1.items()))); x2, w2 = map(np.array, zip(*sorted(p2.items())))
    A, B = [g.ravel() for g in np.meshgrid(x1, x2, indexing='ij')]; w = np.outer(w1, w2).ravel()
    a, b = A + B, A - B
    if f is None: return CMI(w, a, b, (np.mod(a, 2 * lam),))
    F = f(a); return CMI(w, a, b, (F,)) + H(w, F, b) - H(w, b)

def dgauss(s, R, c=0.0):
    return normd({x: math.exp(-(x - c) ** 2 / (2 * s * s)) for x in range(-R, R + 1)})

sec = (sys.argv[1] if len(sys.argv) > 1 else 'all') if __name__ == '__main__' else None

if sec in ('all', 'id'):
    print('== 恒等式（乱数・非同分布）: m-J3=x-J2=y-J1, x=m, m+-y+=J2p-J1p, m+-m=J2p-K1, J1-J2 のエントロピー式, dD = J1-J2-k+D/2+d[b;-b]')
    for t in range(4):
        n1, n2 = rng.integers(3, 6, 2)
        p1 = normd({int(v): float(u) for v, u in zip(rng.choice(np.arange(-4, 6), n1, replace=False), rng.random(n1))})
        p2 = normd({int(v): float(u) for v, u in zip(rng.choice(np.arange(-4, 6), n2, replace=False), rng.random(n2))})
        q = allq(p1, p2)
        D = q['d11'] + q['d22']
        e = [q['m'] - q['J3'] - (q['x'] - q['J2']), q['m'] - q['J3'] - (q['y'] - q['J1']), q['x'] - q['m'],
             (q['mp'] - q['yp']) - (q['J2p'] - q['J1p']), (q['mp'] - q['m']) - (q['J2p'] - q['K1']),
             (q['J1'] - q['J2']) - (q['dbb'] - q['dbmb'] + 2 * q['k'] - D),
             q['dD'] - (q['J1'] - q['J2'] - q['k'] + D / 2 + q['dbmb']),
             q['J2'] - q['J3'], q['J2p'] - q['J3p']]
        print(' 誤差', ' '.join(f'{v:+.1e}' for v in e), ' (支え', sorted(p1), sorted(p2), ')')

if sec in ('all', 'bern'):
    p = {0: .5, 1: .5}; q = allq(p, p)
    print('== Bern(1/2):', {k: round(v, 5) for k, v in q.items() if k.startswith('J')})
    p = {0: .3, 1: .7}; q = allq(p, p)
    print('== Bern(0.7):', {k: round(v, 5) for k, v in q.items() if k.startswith('J')})

if sec in ('all', 'fam'):
    print('== 周期3摂動（σ=3, R=14）')
    for eps in [0.4, 0.2, 0.1, 0.05]:
        p = normd({x: math.exp(-x * x / 18) * (1 + eps * math.cos(2 * math.pi * x / 3)) for x in range(-14, 15)})
        q = allq(p, p); SJ = sum(q[j] for j in ('J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p')); dl = dkb(p, p)
        print(f' ε={eps}: k={q["k"]:.4f} ΣJ={SJ:.3e} J1={q["J1"]:.3e} δ={dl:.3e} m={q["m"]:.3e} δ/ΣJ={dl/SJ:.1f} '
              f'δ/k={dl/q["k"]:.3e} sqrt(ΣJ/k)={math.sqrt(SJ/q["k"]):.3e} sqrt(J1/(2k))={math.sqrt(q["J1"]/(2*q["k"])):.3e}')
    # 補題の仮定（偶奇類の中の比）
    for eps in [0.1, 0.2]:
        s = 3; R = 30
        p = normd({x: math.exp(-x * x / (2 * s * s)) * (1 + eps * math.cos(2 * math.pi * x / 3)) for x in range(-R, R + 1)})
        xs = np.array(sorted(p)); w = np.array([p[k] for k in xs])
        A, B = [g.ravel() for g in np.meshgrid(xs, xs, indexing='ij')]; ww = np.outer(w, w).ravel()
        a, b = A + B, A - B; par = np.mod(a, 2)
        pa = {}; pb = {}; pp = {}
        for ai, bi, wi, ri in zip(a, b, ww, par):
            pa[ai] = pa.get(ai, 0) + wi; pb[bi] = pb.get(bi, 0) + wi; pp[ri] = pp.get(ri, 0) + wi
        rat = np.array([wi * pp[ri] / (pa[ai] * pb[bi]) for ai, bi, wi, ri in zip(a, b, ww, par)])
        mask = (np.abs(a) <= 12) & (np.abs(b) <= 12)
        print(f' 補題の比 ε={eps}（|a|,|b|<=12 の中）: min={rat[mask].min():.4f} max={rat[mask].max():.4f}')
        # δ^rob 上界の試し: f = a mod q
        for qq in [2, 3, 4, 6, 12]:
            print(f'   f=a mod {qq}: I(a:b|f)+H(f|b)={dkb(p, p, f=lambda v: np.mod(v, qq)):.4e}', end='')
        print(f'  δ^Z={dkb(p, p):.4e}')

if sec in ('all', 'lat'):
    print('== 格子の例')
    G = dgauss(1.5, 9)
    for t in [0.5, 1e-3, 1e-4]:
        p = normd(conv({2 * x: v for x, v in G.items()}, {0: 1 - t, 1: t}))
        q = allq(p, p); SJ = sum(q[j] for j in ('J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p'))
        print(f' 2G+Bern({t}): k={q["k"]:.4f} ΣJ={SJ:.2e} δ^Z={dkb(p,p):.4f} f=a mod 4: {dkb(p,p,f=lambda v: np.mod(v,4)):.2e}')
    Gw = dgauss(0.8, 2); Gs = dgauss(0.8, 2)
    p = normd(conv(Gw, {17 * x: v for x, v in Gs.items()}))
    q = allq(p, p); SJ = sum(q[j] for j in ('J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p'))
    model = lambda v: np.mod(np.rint(v / 17).astype(np.int64), 2) * 2 + np.mod(v - 17 * np.rint(v / 17).astype(np.int64), 2)
    print(f' Gw+17Gs: k={q["k"]:.4f} ΣJ={SJ:.2e} δ^Z={dkb(p,p):.4f}  模型の偶奇 f: {dkb(p,p,f=model):.3e}')
    qw = allq(Gw, Gw); print(f'   成分 Gw の ΣJ×2 = {2*sum(qw[j] for j in ("J1","J2","J3","J1p","J2p","J3p")):.2e}')

if sec in ('all', 'pair'):
    p1 = dgauss(1.5, 9); p2 = dgauss(2.5, 12)
    q = allq(p1, p2)
    print(f'== G(1.5) 対 G(2.5): δ={dkb(p1,p2):.4f} J1={q["J1"]:.4f} J2={q["J2"]:.4f} J1p={q["J1p"]:.4f} J2p={q["J2p"]:.4f} k={q["k"]:.4f}')
