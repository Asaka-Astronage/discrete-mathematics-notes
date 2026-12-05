import numpy as np, math
def H(w):
    w = w[w > 0]; return float(-(w * np.log(w)).sum())
def Hrows(rows, w):
    rows = np.ascontiguousarray(rows)
    if rows.ndim == 1: rows = rows[:, None]
    if rows.shape[1] == 0: return 0.0
    v = rows.view([('', rows.dtype)] * rows.shape[1]).ravel()
    _, inv = np.unique(v, return_inverse=True)
    return H(np.bincount(inv.ravel(), weights=w))
class Quad:
    def __init__(self, pts, w):
        pts = np.asarray(pts, dtype=np.int64)
        if pts.ndim == 1: pts = pts[:, None]
        w = np.asarray(w, float); w = w / w.sum(); self.pts, self.w = pts, w
        N = len(w); i = np.arange(N); I1, I2, I3, I4 = [g.ravel() for g in np.meshgrid(i, i, i, i, indexing='ij')]
        self.W = w[I1] * w[I2] * w[I3] * w[I4]
        x1, x2, y1, y2 = pts[I1], pts[I2], pts[I3], pts[I4]
        self.S = x1 + x2 + y1 + y2; self.P = x1 - x2 + y1 - y2; self.Q = x1 - x2 - y1 + y2; self.Z = x1 + x2 - y1 - y2
        j = np.arange(N); A, B = [g.ravel() for g in np.meshgrid(j, j, indexing='ij')]
        self.HX = H(w); self.Hb = Hrows(pts[A] - pts[B], w[A] * w[B]); self.k = self.Hb - self.HX
        self.h = {}
    def Hof(self, names):
        key = ''.join(sorted(names))
        if key not in self.h:
            self.h[key] = Hrows(np.hstack([getattr(self, c) for c in key]), self.W)
        return self.h[key]
    def cmi(self, a, b, c):   # I(a:b|c)
        return self.Hof(a + c) + self.Hof(b + c) - self.Hof(c) - self.Hof(a + b + c)
    def allJ(self):
        d = dict(k=self.k, J1=self.cmi('Z', 'Q', 'P'), J2=self.cmi('Z', 'P', 'Q'), J3=self.cmi('P', 'Q', 'Z'),
                 J1p=self.cmi('S', 'P', 'Q'), J2p=self.cmi('S', 'Q', 'P'), J3p=self.cmi('S', 'Z', 'P'))
        d['sumJ'] = sum(d[x] for x in ('J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p')); return d
    def IPQ(self): return self.Hof('P') + self.Hof('Q') - self.Hof('PQ')
    def F(self, lab):
        """lab: 4つ組ごとの f(P) の値（P の関数であること）。F = I(P:Q|f)+H(f|Q) を定義どおり。"""
        lab = np.asarray(lab)
        if lab.ndim == 1: lab = lab[:, None]
        Hf = Hrows(lab, self.W); HfQ = Hrows(np.hstack([lab, self.Q]), self.W) - self.Hof('Q')
        HPf = self.Hof('P') - Hf                       # f は P の関数
        HPQf = self.Hof('PQ') - HfQ - self.Hof('Q') + self.Hof('Q')  # H(P|Q,f)=H(P,Q)-H(Q,f)
        HP_Qf = self.Hof('PQ') - (HfQ + self.Hof('Q'))
        return (HPf - HP_Qf) + HfQ
    def fl(self, name):
        P = self.P
        if name == 'const': return np.zeros(len(P), dtype=np.int64)
        if name == 'id': return P
        if name == 'mod2': return P % 2
        if name == 'abs':
            s = np.zeros(len(P), dtype=np.int64)
            for c in range(P.shape[1]): s = np.where(s == 0, np.sign(P[:, c]), s)
            return P * np.where(s == 0, 1, s)[:, None]
        if name == 'v2cap2':   # {奇, 2 mod 4, 0 mod 4}（n=1）
            return np.where(P % 2 == 1, 0, np.where(P % 4 == 2, 1, 2))
        raise KeyError(name)
    def best(self, names=('const', 'id', 'mod2', 'abs'), extra=None):
        tab = {n: self.F(self.fl(n)) for n in names}
        if extra:
            for n, lab in extra.items(): tab[n] = self.F(lab)
        n = min(tab, key=tab.get); return n, tab[n], tab
def dgauss(sigma, R, mu=0.0):
    x = np.arange(-R, R + 1); return x, np.exp(-(x - mu) ** 2 / (2 * sigma ** 2))
def convZ(x1, w1, x2, w2):
    d = {}
    for a, u in zip(x1, w1):
        for b, v in zip(x2, w2): d[a + b] = d.get(a + b, 0) + u * v
    xs = sorted(d); return np.array(xs), np.array([d[x] for x in xs])
