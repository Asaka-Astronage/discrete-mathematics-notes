# 第7回 二歩目：Zenodo 24738727 の終盤の比を測る評価器。単位 nats。
# 群 G = Z/m1 x ... x Z/mr（shape）。分布は長さ N の配列（itertools.product の順）。
# 経路A：FFT（fftn）。経路B：添字の表（加法の表 T[i,j] による bincount の畳み込み、FFT を使わない）。
import numpy as np, itertools, math

class G:
    def __init__(self, shape):
        self.shape = tuple(shape); self.N = int(np.prod(shape))
        self.el = np.array(list(itertools.product(*[range(m) for m in self.shape])), dtype=np.int64)
        self.mul = np.array([int(np.prod(self.shape[i+1:])) for i in range(len(self.shape))], dtype=np.int64)
        self.exp = int(np.lcm.reduce(self.shape))
        self._add = None
    def idx(self, E):
        E = np.asarray(E) % np.array(self.shape); return (E * self.mul).sum(-1)
    def dil_index(self, v):
        """x -> v x の添字の写像"""
        return self.idx(self.el * v)
    def add_table(self):
        if self._add is None:
            S = self.el[:, None, :] + self.el[None, :, :]
            self._add = self.idx(S)
        return self._add

def H(p):
    p = np.asarray(p, dtype=float); q = p[p > 1e-300]; return float(-(q * np.log(q)).sum())

def dil(g, p, v):
    out = np.zeros(g.N); np.add.at(out, g.dil_index(v), p); return out

# ---- 経路A（FFT） ----
def _f(g, p): return np.fft.fftn(np.asarray(p, float).reshape(g.shape))
def _if(g, F): return np.clip(np.real(np.fft.ifftn(F)), 0, None).ravel()
def convA(g, *ps):
    F = 1
    for p in ps: F = F * _f(g, p)
    r = _if(g, F); return r / r.sum()
def negA(g, p): return dil(g, p, -1)

# ---- 経路B（添字の表） ----
def convB(g, *ps):
    T = g.add_table(); r = np.asarray(ps[0], float)
    for p in ps[1:]:
        r = np.bincount(T.ravel(), weights=np.outer(r, p).ravel(), minlength=g.N)
    return r

def quantities(g, U, q=None, route="A"):
    """U の比に要る量。q 個の和、Σ_{v=1}^{q-1} v U_v、d[U;U]、σ[U]。"""
    q = q or g.exp
    conv = convA if route == "A" else convB
    U = np.asarray(U, float); U = U / U.sum()
    HU = H(U)
    Sq = conv(g, *([U] * q)) if route == "A" else _powB(g, U, q)
    Lin = conv(g, *[dil(g, U, v) for v in range(1, q)])
    dUU = H(conv(g, U, dil(g, U, -1))) - HU
    sig = H(conv(g, U, U)) - HU
    Dq = H(Sq) - HU
    lin = H(Lin) - HU
    return dict(HU=HU, Dq=Dq, sigma=sig, dUU=dUU, lin=lin)

def _powB(g, U, q):
    r = U.copy()
    for _ in range(q - 1): r = convB(g, r, U)
    return r

def ratios(g, U, q=None, route="A"):
    Q = quantities(g, U, q, route)
    eps = 1e-300
    Q["Rb"] = Q["Dq"] / max(Q["sigma"], eps)          # (P2): D[Y^q]/σ[Y] ≤ q-1
    Q["Rc"] = Q["lin"] / max(Q["dUU"], eps)           # 補題5: (H[ΣvU_v]-H[U])/d[U;U] ≤ Λ(q)
    Q["R33"] = Q["dUU"] / max(Q["Dq"], eps)           # (33): d[U;U]/D[U^q] ≤ q/(q-1)
    Q["Rcomb"] = Q["lin"] / max(Q["Dq"], eps)         # (48) の鎖：(H[ΣvU_v]-H[U])/D[U^q] ≤ Λ q/(q-1)
    Q["Rbd"] = Q["Dq"] / max(Q["dUU"], eps)           # (13): D[Y^q]/d[Y;Y] ≤ q（競合 (23) の換算）
    return Q

def sm(z):
    z = np.asarray(z, float); z = z - z.max(); e = np.exp(z); return e / e.sum()
