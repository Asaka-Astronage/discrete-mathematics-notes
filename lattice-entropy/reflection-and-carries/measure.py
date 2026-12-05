"""Z での終盤の量を測る（浮動小数＝区分「数値」）。
変数 (X1,X2,X1t,X2t) 独立、X1t~X1, X2t~X2。
 U=X1-X2, V=X1t-X2, W=X1+X1t, S=X1-X2+X1t-X2t。 T=(U,V,-W) は T1+T2+T3 = -2*X2。
 mode='int' は Z、mode='xor' は F_2^n（点をビット列の整数で表し、奇数係数の XOR）。
"""
import sys, json, math, itertools
import numpy as np

def Hvec(w):
    w = w[w > 0]; return float(-(w * np.log(w)).sum())

class Quad:
    def __init__(self, p1, p2, mode='int'):
        # p = (points int array, probs)
        self.mode = mode
        x1, w1 = p1; x2, w2 = p2
        self.pts = [x1, x2, x1, x2]
        ws = [w1, w2, w1, w2]
        shp = lambda i, a: a.reshape([-1 if j == i else 1 for j in range(4)])
        self.grid = [shp(i, np.asarray(self.pts[i], dtype=np.int64)) for i in range(4)]
        W = shp(0, w1) * shp(1, w2) * shp(2, w1) * shp(3, w2)
        self.W = W.ravel()
        self.shape = W.shape
        self.maxabs = max(int(np.abs(x).max()) for x in self.pts)
        self.cache = {}
    def form(self, c):
        if self.mode == 'xor':
            v = np.zeros(self.shape, dtype=np.int64)
            for ci, g in zip(c, self.grid):
                if ci % 2: v = v ^ g
            return v.ravel()
        v = np.zeros(self.shape, dtype=np.int64)
        for ci, g in zip(c, self.grid):
            if ci: v = v + ci * g
        return v.ravel()
    def dist(self, forms):
        """同時分布（キー → 確率）の確率ベクトルを返す"""
        key = None
        B = 8 * self.maxabs + 3 if self.mode == 'int' else self.maxabs + 1
        off = 4 * self.maxabs + 1 if self.mode == 'int' else 0
        for c in forms:
            v = self.form(c) + off
            key = v if key is None else key * B + v
        rng = B ** len(forms)
        if rng <= 2e6:
            return np.bincount(key, weights=self.W, minlength=1)
        u, inv = np.unique(key, return_inverse=True)
        return np.bincount(inv.ravel(), weights=self.W)
    def H(self, *forms):
        k = tuple(forms)
        if k not in self.cache: self.cache[k] = Hvec(self.dist(forms))
        return self.cache[k]
    def table(self, f1, f2):
        """(f1,f2) の同時分布を疎な dict 風の (vals1, vals2, probs) で返す"""
        a = self.form(f1); b = self.form(f2)
        B = 8 * self.maxabs + 3; off = 4 * self.maxabs + 1
        key = (a + off) * B + (b + off)
        u, inv = np.unique(key, return_inverse=True)
        pr = np.bincount(inv.ravel(), weights=self.W)
        return u // B - off, u % B - off, pr

U = (1, -1, 0, 0); V = (0, -1, 1, 0); Wf = (1, 0, 1, 0); S = (1, -1, 1, -1)
A = (1, 1, 0, 0); D1 = (1, 0, -1, 0); D2 = (0, 1, 0, -1); Wp = (0, 1, 0, 1); X2pX1t = (0, 1, 1, 0)
X1 = (1, 0, 0, 0); X2 = (0, 1, 0, 0)

def fibre_product_distance(q):
    """𝔇 = E_s d[(U|S=s);(−V|S=s)]（s ごとに独立な写しの積の結合で U+V' のエントロピー）。Z のみ。"""
    us, ss, pu = q.table(U, S); vs, ss2, pv = q.table(V, S)
    tot = 0.0; HUs = 0.0; HVs = 0.0
    svals = np.unique(ss)
    for s in svals:
        mu = ss == s; mv = ss2 == s
        ps = pu[mu].sum()
        a = pu[mu] / ps; b = pv[mv] / ps
        ua = us[mu]; vb = vs[mv]
        lo = ua.min(); A_ = np.zeros(ua.max() - lo + 1); A_[ua - lo] = a
        lo2 = vb.min(); B_ = np.zeros(vb.max() - lo2 + 1); B_[vb - lo2] = b
        c = np.convolve(A_, B_)
        tot += ps * (Hvec(c) - 0.5 * Hvec(a) - 0.5 * Hvec(b))
    return tot

def measure(p1, p2, mode='int', fib=True):
    q = Quad(p1, p2, mode)
    H = q.H
    H1 = Hvec(p1[1]); H2 = Hvec(p2[1])
    HS = H(S)
    r = {}
    r['H1'] = H1; r['H2'] = H2
    r['k'] = H(U) - H1 / 2 - H2 / 2
    r['k_minus'] = H(A) - H1 / 2 - H2 / 2
    r['d11'] = H(D1) - H1; r['d22'] = H(D2) - H2
    r['d11m'] = H(Wf) - H1; r['d22m'] = H(Wp) - H2
    r['sumdoubling_b'] = HS - H(U)
    I = lambda f, g: H(f, S) + H(g, S) - H(f, g, S) - HS
    r['I_UV_S'] = I(U, V); r['I_VW_S'] = I(V, Wf); r['I_WU_S'] = I(Wf, U)
    # 反射の欠損 D_k = H[Ti+Tj|S] − H[Tk|S]、T=(U,V,−W)
    D3 = H(D2, S) - H(Wf, S)          # U+V ≅ −D2（S を固定）, W ≅ X2+X2t
    D2_ = H(X2pX1t, S) - H(V, S)      # U−W = −(X2+X1t)
    D1_ = H(A, S) - H(U, S)           # V−W = −(X1+X2)
    r['D1'] = D1_; r['D2'] = D2_; r['D3'] = D3
    r['R2'] = D3
    r['R2_check'] = (r['d22'] - r['d22m']) + (HS - H(Wf)) - (H(D2) + HS - H(D2, S))
    r['Rb_check'] = (r['k_minus'] - r['k']) + (HS - H(U)) - (H(A) + HS - H(A, S))
    r['Gamma2'] = H(D2) + HS - H(D2, S)     # I(X2−X2t : S)
    r['Gamma1'] = H(D1) + HS - H(D1, S)
    r['I_a_S'] = H(A) + HS - H(A, S)
    r['errL72'] = (2.0 / 3) * (D1_ + D2_ + D3)      # 補題 7.2′ の誤差項
    r['err_indep'] = (1.0 / 3) * (D1_ + D2_ + D3)    # 対ごとに独立な場合の (3.9) の一般化
    r['Dfib_real'] = H(D2, S) - 0.5 * H(U, S) - 0.5 * H(V, S)   # 元の結合での H[U+V|S]−½H[U|S]−½H[V|S]
    r['bsg_rhs_UV'] = 3 * r['I_UV_S'] + 2 * H(D1, S) - H(U, S) - H(V, S)   # A.2 を (U,−V) に
    if fib and mode == 'int':
        r['Dfib'] = fibre_product_distance(q)
    else:
        r['Dfib'] = None
    return r

def gauss(sigma, R, mean=0.0, tilt=0.0):
    xs = np.arange(-R, R + 1)
    w = np.exp(-((xs - mean) ** 2) / (2 * sigma ** 2)) * (1 + tilt * (-1.0) ** xs)
    return xs, w / w.sum()
def mixdust(sigma, R, t):
    xs, w = gauss(sigma, R)
    dust = [s * 2 ** j for j in range(4, 8) for s in (1, -1)]
    pts = np.concatenate([xs, np.array(dust)]); pr = np.concatenate([(1 - t) * w, np.full(8, t / 8)])
    atoms, index = np.unique(pts, return_inverse=True)
    return atoms, np.bincount(index, weights=pr)

def row(id_, family, sigma, r, extra=None):
    k = r['k']
    out = {"id": id_, "family": family, "sigma": sigma, "k": k, "I_UV_S": r['I_UV_S'], "I_VW_S": r['I_VW_S'],
           "I_WU_S": r['I_WU_S'], "err_term": r['R2'], "err_over_k": (r['R2'] / k if k > 1e-6 else None)}
    for key in ('k_minus', 'd11', 'd22', 'd11m', 'd22m', 'sumdoubling_b', 'D1', 'D2', 'D3', 'Gamma1', 'Gamma2', 'I_a_S',
                'errL72', 'err_indep', 'Dfib', 'Dfib_real', 'bsg_rhs_UV', 'R2_check', 'Rb_check'):
        out[key] = r[key]
    if extra: out.update(extra)
    return out

if __name__ == "__main__":
    which = sys.argv[1]
    rows = []
    if which == 'iid':
        radii = {1: (6, 9), 2: (12, 16), 3: (18, 24), 4: (20, 28), 5: (25, 32), 6: (27, 36), 7: (28, 38), 8: (32, 40)}
        for s in range(1, 9):
            Rs, Rl = radii[s]
            ra = measure(gauss(s, Rs), gauss(s, Rs))
            rb = measure(gauss(s, Rl), gauss(s, Rl))
            rows.append(row(f"iid:sigma={s}", "iid", s, rb, {"R": Rl, "R_alt": Rs, "k_altR": ra['k'], "err_term_altR": ra['R2'],
                                                              "I_UV_S_altR": ra['I_UV_S'], "Dfib_altR": ra['Dfib'], "Gamma2_altR": ra['Gamma2']}))
            print(json.dumps(rows[-1]), flush=True)
    elif which == 'other':
        for (s1, s2) in [(1, 4), (2, 4), (2, 6), (3, 6)]:
            ra = measure(gauss(s1, 6 * s1), gauss(s2, 6 * s2)); rb = measure(gauss(s1, 8 * s1), gauss(s2, 8 * s2))
            rows.append(row(f"widths:sigma1={s1},sigma2={s2}", "widths", [s1, s2], rb, {"R": "8sigma", "R_alt": "6sigma", "k_altR": ra['k'], "err_term_altR": ra['R2'], "I_UV_S_altR": ra['I_UV_S'], "Dfib_altR": ra['Dfib']}))
            print(json.dumps(rows[-1]), flush=True)
        for t in (0.001, 0.01, 0.05):
            ra = measure(mixdust(3, 18, t), mixdust(3, 18, t)); rb = measure(mixdust(3, 24, t), mixdust(3, 24, t))
            rows.append(row(f"dust:t={t}", "gauss+dust", 3, rb, {"R": 24, "R_alt": 18, "k_altR": ra['k'], "err_term_altR": ra['R2'], "I_UV_S_altR": ra['I_UV_S'], "Dfib_altR": ra['Dfib']}))
            print(json.dumps(rows[-1]), flush=True)
        for s in (1.2, 2, 3):
            for eps in (0.1, 0.5):
                Rs, Rl = int(6 * s) + 1, int(8 * s) + 1
                ra = measure(gauss(s, Rs, tilt=eps), gauss(s, Rs, tilt=eps)); rb = measure(gauss(s, Rl, tilt=eps), gauss(s, Rl, tilt=eps))
                rows.append(row(f"tilt:sigma={s},eps={eps}", "parity-tilt", s, rb, {"R": Rl, "R_alt": Rs, "k_altR": ra['k'], "err_term_altR": ra['R2'], "I_UV_S_altR": ra['I_UV_S'], "Dfib_altR": ra['Dfib']}))
                print(json.dumps(rows[-1]), flush=True)
        # 比較用（Gauss でない）
        for N in (8, 32):
            p = (np.arange(N), np.full(N, 1.0 / N)); r = measure(p, p)
            rows.append(row(f"uniform:N={N}", "uniform-interval", None, r)); print(json.dumps(rows[-1]), flush=True)
        sid = np.array([0, 1, 3, 7, 12, 20]); p = (sid, np.full(6, 1 / 6)); r = measure(p, p)
        rows.append(row("sidon:n=6", "sidon", None, r)); print(json.dumps(rows[-1]), flush=True)
        for pb in (0.1, 0.5):
            p = (np.array([0, 1]), np.array([1 - pb, pb])); r = measure(p, p)
            rows.append(row(f"bernoulli:p={pb}", "bernoulli", None, r)); print(json.dumps(rows[-1]), flush=True)
        p = (np.arange(-30, 31), np.array([math.comb(60, j) for j in range(61)], dtype=float) / 2.0 ** 60); r = measure(p, p)
        rows.append(row("binomial:n=60", "binomial", math.sqrt(15), r)); print(json.dumps(rows[-1]), flush=True)
    elif which == 'f2':
        rng = np.random.default_rng(1)
        for t in range(4):
            w1 = rng.random(8) ** 3; w2 = rng.random(8) ** 3
            r = measure((np.arange(8), w1 / w1.sum()), (np.arange(8), w2 / w2.sum()), mode='xor', fib=False)
            rows.append(row(f"f2cube:seed={t}", "F2^3 random", None, r)); print(json.dumps(rows[-1]), flush=True)
