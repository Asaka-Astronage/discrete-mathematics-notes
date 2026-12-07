"""Entropy distances on finite products of cyclic groups."""
import numpy as np, itertools, math

def rref_mats(p, n, r):
    """F_p 上の r×n の階数 r の RREF 行列を全部。"""
    out = []
    for piv in itertools.combinations(range(n), r):
        free = [(i, j) for i in range(r) for j in range(piv[i] + 1, n) if j not in piv]
        for vals in itertools.product(range(p), repeat=len(free)):
            M = np.zeros((r, n), dtype=np.int64)
            for i in range(r): M[i, piv[i]] = 1
            for (i, j), v in zip(free, vals): M[i, j] = v
            out.append(M)
    return out

class Grp:
    def __init__(self, shape, generic=False):
        if not shape or any(isinstance(m, bool) or not isinstance(m, (int,np.integer)) or m < 2 for m in shape):
            raise ValueError("each cyclic factor must have order at least 2")
        self.shape = tuple(shape); self.N = int(np.prod(shape)); self.r = len(shape)
        self.el = np.array(list(itertools.product(*[range(m) for m in self.shape])), dtype=np.int64)
        labels = []; orders = []
        isfp = len(set(shape)) == 1 and all(shape[0] % q for q in range(2, shape[0])) and not generic
        if isfp:
            p, n = shape[0], self.r
            for codim in range(n + 1):
                if codim == 0:
                    labels.append(np.zeros(self.N, dtype=np.int64)); orders.append(self.N); continue
                for M in rref_mats(p, n, codim):
                    v = (self.el @ M.T) % p
                    labels.append((v * (p ** np.arange(codim))).sum(1)); orders.append(p ** (n - codim))
        else:
            for Hs in self._subgroups():
                lab = -np.ones(self.N, dtype=np.int64); c = 0; ix = {tuple(e): i for i, e in enumerate(self.el)}
                for i, e in enumerate(self.el):
                    if lab[i] >= 0: continue
                    for h in Hs: lab[ix[tuple((a + b) % m for a, b, m in zip(e, h, self.shape))]] = c
                    c += 1
                labels.append(lab); orders.append(len(Hs))
        o = np.argsort(orders, kind="stable")
        self.labels = [labels[i] for i in o]; self.orders = np.array([orders[i] for i in o])
        self.nq = [self.N // h for h in self.orders]; self.logH = np.log(self.orders); self.nsub = len(o)
    def _subgroups(self):
        el = [tuple(e) for e in self.el]; zero = tuple(0 for _ in self.shape)
        def gen(gs):
            S = {zero}; fr = [zero]
            while fr:
                nf = []
                for s in fr:
                    for g in gs:
                        t = tuple((a + b) % m for a, b, m in zip(s, g, self.shape))
                        if t not in S: S.add(t); nf.append(t)
                fr = nf
            return frozenset(S)
        subs = {gen([])}; cur = {gen([g]) for g in el}; subs |= cur
        for _ in range(self.r - 1):
            nxt = {gen(list(Hs) + [g]) for Hs in cur for g in el if g not in Hs} - subs; subs |= nxt; cur = nxt
        return [sorted(s) for s in subs]

def H(p):
    q = p[p > 1e-300]; return float(-(q * np.log(q)).sum())
def gH(p):
    return -(np.log(np.maximum(p, 1e-300)) + 1.0)

def _dd(G, a, b, grad=False):
    """d[a;b] と（grad なら）a, b についての勾配。"""
    sh = G.shape; fa = np.fft.fftn(a.reshape(sh)); fb = np.fft.fftn(b.reshape(sh))
    r = np.clip(np.real(np.fft.ifftn(fa * np.conj(fb))), 0, None).ravel()
    val = H(r) - 0.5 * H(a) - 0.5 * H(b)
    if not grad: return val
    fg = np.fft.fftn(gH(r).reshape(sh))
    ga = np.real(np.fft.ifftn(fg * fb)).ravel() - 0.5 * gH(a)
    gb = np.real(np.fft.ifftn(fa * np.conj(fg))).ravel() - 0.5 * gH(b)
    return val, ga, gb

def parts(G, nu1, nu2, x1, x2):
    """k, D, A（部分群ごと、位数の昇順）"""
    k = _dd(G, x1, x2); D = _dd(G, nu1, x1) + _dd(G, nu2, x2)
    h = 0.5 * (H(nu1) + H(nu2)); A = np.empty(G.nsub)
    for i in range(G.nsub):
        A[i] = H(np.bincount(G.labels[i], weights=nu1, minlength=G.nq[i])) + H(np.bincount(G.labels[i], weights=nu2, minlength=G.nq[i])) + G.logH[i] - h
    return k, D, A

def parts_grad(G, nu1, nu2, x1, x2, T=0.0):
    """k, D, sA（T>0 なら soft-min、T=0 なら min）と、それぞれの (nu1,nu2,x1,x2) についての勾配。"""
    N = G.N
    k, gka, gkb = _dd(G, x1, x2, True)
    d1, g1n, g1x = _dd(G, nu1, x1, True); d2, g2n, g2x = _dd(G, nu2, x2, True)
    z = np.zeros(N); D = d1 + d2
    gk = [z, z, gka, gkb]; gD = [g1n, g2n, g1x, g2x]
    h = 0.5 * (H(nu1) + H(nu2)); A = np.empty(G.nsub); Q1 = []; Q2 = []
    for i in range(G.nsub):
        q1 = np.bincount(G.labels[i], weights=nu1, minlength=G.nq[i]); q2 = np.bincount(G.labels[i], weights=nu2, minlength=G.nq[i])
        Q1.append(q1); Q2.append(q2); A[i] = H(q1) + H(q2) + G.logH[i] - h
    if T > 0:
        w = np.exp(-(A - A.min()) / T); w /= w.sum(); sA = float(A.min() - T * math.log(np.exp(-(A - A.min()) / T).sum()))
    else:
        w = np.zeros(G.nsub); w[A.argmin()] = 1; sA = float(A.min())
    g1 = -0.5 * gH(nu1); g2 = -0.5 * gH(nu2)
    for i in np.nonzero(w > 1e-12)[0]:
        g1 = g1 + w[i] * gH(Q1[i])[G.labels[i]]; g2 = g2 + w[i] * gH(Q2[i])[G.labels[i]]
    gA = [g1, g2, z, z]
    return k, D, sA, A, gk, gD, gA

def eta_thr(G, ds):
    k, D, A = parts(G, *ds); den = A.min() - D
    return (k / den if den > 1e-12 else float("inf")), k, D, float(A.min())

# ---------- 経路B：dict の総当たり ----------
def eval_dict(shape, nu1, nu2, x1, x2):
    el = list(itertools.product(*[range(m) for m in shape]))
    def Hd(d): return -sum(v * math.log(v) for v in d.values() if v > 1e-300)
    def dif(a, b):
        o = {}
        for x, px in a.items():
            if px <= 0: continue
            for y, py in b.items():
                if py <= 0: continue
                zz = tuple((i - j) % m for i, j, m in zip(x, y, shape)); o[zz] = o.get(zz, 0) + px * py
        return o
    def d(a, b): return Hd(dif(a, b)) - 0.5 * Hd(a) - 0.5 * Hd(b)
    D_ = lambda v: {e: float(q) for e, q in zip(el, v)}
    n1, n2, a, b = D_(nu1), D_(nu2), D_(x1), D_(x2)
    k = d(a, b); D = d(n1, a) + d(n2, b)
    zero = tuple(0 for _ in shape)
    def gen(gs):
        S = {zero}; fr = [zero]
        while fr:
            nf = []
            for s in fr:
                for g in gs:
                    t = tuple((i + j) % m for i, j, m in zip(s, g, shape))
                    if t not in S: S.add(t); nf.append(t)
            fr = nf
        return frozenset(S)
    subs = {gen([])}; cur = {gen([g]) for g in el}; subs |= cur
    for _ in range(len(shape) - 1):
        nxt = {gen(list(Hs) + [g]) for Hs in cur for g in el if g not in Hs} - subs; subs |= nxt; cur = nxt
    A = min(d(n1, {h: 1 / len(Hs) for h in Hs}) + d(n2, {h: 1 / len(Hs) for h in Hs}) for Hs in subs)
    return k, D, A, len(subs)

def sm(z):
    z = z - z.max(); e = np.exp(z); return e / e.sum()
