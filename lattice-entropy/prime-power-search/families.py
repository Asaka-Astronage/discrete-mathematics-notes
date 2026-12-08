# 第7回の出発点の族 g1〜g6（F_p^n、n>=1）。各関数は 4 つの分布 [nu1, nu2, x1, x2]（長さ N、和 1）を返す。
# g1  直線の上の 1 次元 Gauss（4 つとも同じ直線。幅は同じ／別々）
# g2a 一般の位置の n 次元の離散 Gauss、4 つとも同じ M（F_p の基底の取り替えで積と同値＝対照）
# g2b 積にならない形：分布ごとに別の M／d=n+1 次元の Gauss の射影／相関つきの格子 Gauss を M で回す
# g3  二次形式の Gauss exp(−Q(x~)/σ²)（Q は対角でない正定値の整数形式、x~ は中心に持ち上げ）
# g4  部分群に偏った混合：(1−w)·直線の Gauss + w·(その直線を含む平面／直線／全体の一様)、ν と X で w を変える
# g5  役割を崩した型：ν は部分群の一様に近く X は Gauss、abab・aabb・幅の違う型
# g6  乱数（対照）
import numpy as np, math, itertools
FAMS7 = ["g1", "g2a", "g2b", "g3", "g4", "g5", "g6"]
FAMS7X = FAMS7 + ["g7"]   # g7（追加）：集合の一様分布（ℓ1・ℓ2 の球、単体、辺の違う箱、Bohr 集合）を F_p の可逆行列で回したもの。大きさは |S| ≈ √N の周り。
def lift(G):
    p = G.shape[0]; return np.where(G.el > p // 2, G.el - p, G.el).astype(float)
def rand_inv(p, n, rng):
    while True:
        M = rng.integers(0, p, size=(n, n))
        if round(np.linalg.det(M)) % p != 0: return M
def inv_mod(M, p):
    n = M.shape[0]; A = np.concatenate([M % p, np.eye(n, dtype=np.int64)], axis=1).astype(np.int64)
    for c in range(n):
        r = next(i for i in range(c, n) if A[i, c] % p); A[[c, r]] = A[[r, c]]; A[c] = (A[c] * pow(int(A[c, c]), -1, p)) % p
        for i in range(n):
            if i != c: A[i] = (A[i] - A[i, c] * A[c]) % p
    return A[:, n:]
def wrapped(p, sig):
    """Z/p の巻いた Gauss（打ち切りなし相当）"""
    t = np.arange(p)[:, None] + p * np.arange(-6, 7)[None, :]; a = np.exp(-t ** 2 / (2 * sig * sig)).sum(1); return a / a.sum()
def sig_draw(p, rng, tight=None):
    tight = rng.random() < 0.6 if tight is None else tight
    s0 = math.sqrt(p / (2 * math.pi * math.e)) * 1.0   # H ≈ ½log p になる幅（連続の近似）
    return s0 * math.exp(rng.normal() * 0.15) if tight else math.exp(rng.uniform(math.log(0.3), math.log(0.6 * p)))
def line_gauss(G, v, sig):
    """直線 <v> の上の巻いた Gauss（v は非零）。"""
    p = G.shape[0]; n = G.r; w = wrapped(p, sig); a = np.zeros(G.N); idx = (np.outer(np.arange(p), v) % p) @ (p ** np.arange(n - 1, -1, -1)); a[idx] = w; return a
def prod_gauss_basis(G, M, sigs):
    """x = M z mod p、z_j は独立な巻いた Gauss（幅 sigs[j]）。M は n×n 可逆。"""
    p = G.shape[0]; n = G.r; Y = (G.el @ inv_mod(M, p).T) % p; a = np.ones(G.N)
    for j in range(n): a = a * wrapped(p, sigs[j])[Y[:, j]]
    return a / a.sum()
def proj_gauss(G, M, sigs, rng=None):
    """x = M z mod p、z ∈ Z^d（d 列、d は n と違ってよい）。z の箱 [-R,R]^d で足し上げる。"""
    p = G.shape[0]; n = G.r; d = M.shape[1]; R = [int(min(max(3, math.ceil(3.5 * s)), 3 * p)) for s in sigs]
    grids = np.array(list(itertools.product(*[range(-r, r + 1) for r in R])), dtype=np.int64)
    if len(grids) > 400000: grids = grids[np.random.default_rng(0).choice(len(grids), 400000, replace=False)]
    w = np.exp(-((grids / np.array(sigs)) ** 2).sum(1) / 2); idx = ((grids @ M.T) % p) @ (p ** np.arange(n - 1, -1, -1))
    a = np.bincount(idx, weights=w, minlength=G.N); return a / a.sum()
def quad_gauss(G, Q, sig, c=None):
    L = lift(G); p = G.shape[0]
    if c is not None: L = ((G.el - c) % p); L = np.where(L > p // 2, L - p, L).astype(float)
    a = np.exp(-np.einsum("ij,jk,ik->i", L, Q, L) / (2 * sig * sig)); return a / a.sum()
def rand_Q(n, rng):
    if n == 1: return np.array([[1.0]])
    while True:
        B = rng.integers(-2, 3, size=(n, n)); Q = B.T @ B + np.diag(rng.integers(0, 2, n))
        if np.linalg.det(Q) > 0.5 and np.abs(Q - np.diag(np.diag(Q))).sum() > 0: return Q.astype(float)
def U_of(G, i): return (G.labels[i] == 0).astype(float) / G.orders[i]
def sub_containing(G, v, dim):
    """v を含む dim 次元の部分空間の添字（無ければ None）"""
    p = G.shape[0]; n = G.r; iv = int((np.array(v) % p) @ (p ** np.arange(n - 1, -1, -1)))
    c = [i for i in range(G.nsub) if G.orders[i] == p ** dim and G.labels[i][iv] == 0]; return c
def pattern(mk, rng, pat=None):
    """mk() が 1 つの分布を返す。組み方 5 通り（第6回と同じ）。"""
    pat = rng.integers(0, 5) if pat is None else pat
    if pat == 0: a = mk(); return [a, a, a, a]
    if pat == 1: a, b = mk(), mk(); return [a, b, a, b]
    if pat == 2: a, b = mk(), mk(); return [a, a, b, b]
    if pat == 3: return [mk(), mk(), mk(), mk()]
    a, b = mk(), mk(); return [a, b, b, a]
def start7(G, fam, rng):
    p = G.shape[0]; n = G.r; N = G.N
    def rv():
        while True:
            v = rng.integers(0, p, n)
            if v.any(): return v
    if fam == "g1":
        v = rv(); same = rng.random() < 0.5; s = sig_draw(p, rng)
        ds = pattern(lambda: line_gauss(G, v, s if same else sig_draw(p, rng)), rng)
    elif fam == "g2a":
        M = rand_inv(p, n, rng); same = rng.random() < 0.5; s = [sig_draw(p, rng) for _ in range(n)]
        if rng.random() < 0.5: s = [s[0]] * n
        ds = pattern(lambda: prod_gauss_basis(G, M, s if same else [sig_draw(p, rng) for _ in range(n)]), rng)
    elif fam == "g2b":
        var = rng.integers(0, 3); same = rng.random() < 0.5; s0 = sig_draw(p, rng)
        if var == 0:      # 分布ごとに別の M（同時には積にならない）
            ds = pattern(lambda: prod_gauss_basis(G, rand_inv(p, n, rng), [s0 if same else sig_draw(p, rng)] * n), rng, pat=rng.integers(1, 5))
        elif var == 1:    # d = n+1 次元の Gauss の射影（階数 n+1 の一般化等差数列の Gauss 版）
            M = np.concatenate([rand_inv(p, n, rng), rv()[:, None]], axis=1); sc = math.sqrt(p) ** (n / (n + 1.0)) / math.sqrt(2 * math.pi * math.e)
            mk = lambda: proj_gauss(G, M, [sc * math.exp(rng.normal() * 0.3) if not same else sc for _ in range(n + 1)])
            ds = pattern(mk, rng)
        else:             # 相関つきの格子 Gauss：整数の 2 次形式 Q を F_p の可逆行列 M で回す（x = M y、y は中心の持ち上げ）
            M = rand_inv(p, n, rng); Mi = inv_mod(M, p); Q = rand_Q(n, rng); sc = np.linalg.det(Q) ** (0.5 / n)
            def mk():
                s = (s0 if same else sig_draw(p, rng)) * math.sqrt(sc); Y = (G.el @ Mi.T) % p; Y = np.where(Y > p // 2, Y - p, Y).astype(float)
                a = np.exp(-np.einsum("ij,jk,ik->i", Y, Q, Y) / (2 * s * s)); return a / a.sum()
            ds = pattern(mk, rng)
    elif fam == "g3":
        Q = rand_Q(n, rng) if n > 1 else np.array([[1.0]]); sc = np.linalg.det(Q) ** (0.5 / n); same = rng.random() < 0.5; s0 = sig_draw(p, rng); sameQ = rng.random() < 0.6
        ds = pattern(lambda: quad_gauss(G, Q if sameQ else rand_Q(n, rng), (s0 if same else sig_draw(p, rng)) * math.sqrt(sc)), rng)
    elif fam == "g4":
        v = rv(); s0 = sig_draw(p, rng); kind = rng.integers(0, 4)
        cands = sub_containing(G, v, min(2, n)) if kind == 0 else (sub_containing(G, v, 1) if kind == 1 else None)
        if kind <= 1 and cands: u = U_of(G, cands[rng.integers(len(cands))])
        elif kind == 2: u = np.full(N, 1.0 / N)
        else: u = U_of(G, rng.integers(G.nsub))
        wn = rng.choice([0.02, 0.1, 0.3, 0.5, 0.8]); wx = rng.choice([0.0, 0.02, 0.1, 0.3, 0.5])
        if rng.random() < 0.3: wn, wx = wx, wn
        g = lambda: line_gauss(G, v, s0 if rng.random() < 0.5 else sig_draw(p, rng))
        ds = [(1 - wn) * g() + wn * u, (1 - wn) * g() + wn * u, (1 - wx) * g() + wx * u, (1 - wx) * g() + wx * u]
    elif fam == "g5":
        v = rv(); kind = rng.integers(0, 5); s0 = sig_draw(p, rng)
        gx = lambda: (line_gauss(G, v, s0) if rng.random() < 0.5 or n == 1 else prod_gauss_basis(G, rand_inv(p, n, rng), [sig_draw(p, rng) for _ in range(n)]))
        if kind == 0:     # ν は部分群の一様に近く、X は Gauss
            e = rng.choice([0.0, 0.01, 0.1, 0.3]); u1 = U_of(G, rng.integers(G.nsub)); u2 = U_of(G, rng.integers(G.nsub)); a = gx(); b = gx() if rng.random() < 0.5 else a
            ds = [(1 - e) * u1 + e * a, (1 - e) * u2 + e * b, a, b]
        elif kind == 1:   # X は部分群の一様に近く、ν は Gauss
            e = rng.choice([0.01, 0.1, 0.3]); u1 = U_of(G, rng.integers(G.nsub)); a = gx(); b = gx()
            ds = [a, b, (1 - e) * u1 + e * a, (1 - e) * u1 + e * b]
        elif kind == 2:   # abab：ν1=X1=a, ν2=X2=b、幅が違う
            a = line_gauss(G, v, sig_draw(p, rng, False)); b = line_gauss(G, v if rng.random() < 0.5 else rv(), sig_draw(p, rng, False)); ds = [a, b, a, b]
        elif kind == 3:   # aabb：ν1=ν2=a, X1=X2=b、幅が違う
            a = line_gauss(G, v, sig_draw(p, rng, False)); b = line_gauss(G, v if rng.random() < 0.5 else rv(), sig_draw(p, rng, False)); ds = [a, a, b, b]
        else:             # ν は直線の Gauss、X は別の直線の Gauss（交差）
            a = line_gauss(G, v, s0); b = line_gauss(G, rv(), s0); ds = [a, a, b, b] if rng.random() < 0.5 else [a, b, b, a]
    elif fam == "g7":
        Mi = inv_mod(rand_inv(p, n, rng), p); Y = (G.el @ Mi.T) % p; Yc = np.where(Y > p // 2, Y - p, Y).astype(float); kind = rng.integers(0, 5)
        if kind == 0: sc = np.abs(Yc).sum(1)
        elif kind == 1: sc = (Yc ** 2).sum(1)
        elif kind == 2: sc = np.where((Y <= p // 2).all(1), Y.sum(1), 1e9).astype(float)                 # 単体 {y_i ≥ 0, Σ y_i ≤ r}
        elif kind == 3: sc = (np.abs(Yc) / np.exp(rng.normal(size=n) * 0.7)).max(1)                      # 辺の違う箱
        else:                                                                                             # Bohr 集合：n+1 個の指標
            X = rng.integers(0, p, size=(n + 1, n)); t = (G.el @ X.T) % p; sc = np.minimum(t, p - t).max(1).astype(float)
        o = np.argsort(sc, kind="stable")
        def mk():
            m = int(np.clip(round(math.sqrt(N) * math.exp(rng.normal() * 0.35)), 2, N - 1)); a = np.zeros(N); a[o[:m]] = 1.0
            if rng.random() < 0.5: a[o[m:min(N, 2 * m)]] = rng.uniform(0, 0.5)                             # 柔らかい縁
            return a / a.sum()
        ds = pattern(mk, rng)
    else:
        from fp import sm
        mk = lambda: sm(rng.normal(size=N) * rng.choice([0.2, 0.5, 2, 5])); ds = pattern(mk, rng)
    out = []
    for d in ds:
        d = np.clip(np.asarray(d, float), 0, None); out.append(d / d.sum())
    return out
