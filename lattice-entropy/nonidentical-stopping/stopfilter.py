import numpy as np, math
FILTER_SET = "v5:pt+2pt+gauss(w,c)+onesided+sum4(lem5.2)+msum+smooth(G_c;c=0.5..1.5と0.15..3sd,lem5.2)+fibavg4(lem5.1)+fib1(tri)+mod234(avg,cls)+core(q,tri/lem5.1)+end38(lem7.1)+J4"
TH = 1e-300

class Dist:
    """Z 上の有限台の分布。lo = 台の左端、p = 配列。"""
    def __init__(self, lo, p, trim=1e-18):
        p = np.asarray(p, float); p = np.where(p > 0, p, 0.0)
        nz = np.nonzero(p > trim * p.max())[0]
        self.lo = int(lo) + int(nz[0]); self.p = p[nz[0]:nz[-1] + 1].copy(); self.p /= self.p.sum()
    def __len__(self): return len(self.p)
    @property
    def hi(self): return self.lo + len(self.p) - 1
    def xs(self): return np.arange(self.lo, self.lo + len(self.p))
def from_dict(d):
    ks = sorted(k[0] if isinstance(k, tuple) else k for k in d); lo = ks[0]; p = np.zeros(ks[-1] - lo + 1)
    for k, v in d.items(): p[(k[0] if isinstance(k, tuple) else k) - lo] += v
    return Dist(lo, p)
def xlogx_sum(a):
    a = a[a > TH]; return float((a * np.log(a)).sum())
def H(d):
    return -xlogx_sum(d.p if isinstance(d, Dist) else np.asarray(d))
def neg(a): return Dist(-a.hi, a.p[::-1])
def conv(a, b): return Dist(a.lo + b.lo, np.convolve(a.p, b.p))
def sub(a, b): return conv(a, neg(b))
def rd(a, b): return H(sub(a, b)) - H(a) / 2 - H(b) / 2          # Ruzsa 距離
def shift(a, s): return Dist(a.lo + s, a.p)
def scale(a, m):
    p = np.zeros((len(a) - 1) * m + 1); p[::m] = a.p; return Dist(a.lo * m, p)
def mixd(ds, ws):
    lo = min(d.lo for d in ds); hi = max(d.hi for d in ds); p = np.zeros(hi - lo + 1)
    for d, w in zip(ds, ws): p[d.lo - lo:d.lo - lo + len(d)] += w * d.p
    return Dist(lo, p)
def gauss(sigma, mean=0.0, Rs=8.0):
    R = int(Rs * sigma) + 2; c = int(round(mean)); x = np.arange(c - R, c + R + 1)
    return Dist(c - R, np.exp(-(x - mean) ** 2 / (2 * sigma ** 2)), trim=0)
def unif(N): return Dist(0, np.ones(N))
def point(): return Dist(0, [1.0])
def mean_sd(a):
    x = a.xs(); m = float((x * a.p).sum()); return m, math.sqrt(float(((x - m) ** 2 * a.p).sum()))

class CJ:
    def __init__(self, lo, M, row_lo=0):
        w = M.sum(1); keep = w > 1e-15; self.lo = lo; self.M = M[keep]; self.w = self.M.sum(1); self.y = row_lo + np.nonzero(keep)[0]
        self.M = self.M / self.w.sum(); self.w = self.w / self.w.sum()
    def HXgY(self): return -xlogx_sum(self.M.ravel()) + xlogx_sum(self.w)       # H(X|Y)
    def IXY(self): return -xlogx_sum(self.M.sum(0)) - self.HXgY()                # I(X:Y)
    def row(self, i): return Dist(self.lo, self.M[i] / self.w[i])
def fibre(p, q):
    """(X | X+Yq)：行 g = x + y。差で条件づけるなら q に neg を渡す。"""
    Lp, Lq = len(p), len(q); M = np.zeros((Lp + Lq - 1, Lp))
    for i in range(Lp): M[i:i + Lq, i] = p.p[i] * q.p
    return CJ(p.lo, M, p.lo + q.lo)
def modclass(p, m):
    M = np.zeros((m, len(p))); x = p.xs()
    for r in range(m): M[r, x % m == r] = p.p[x % m == r]
    return CJ(p.lo, M)
def cond_rd(A, B, diag=False):
    """d[X1|Y1;X2|Y2] = H(X1-X2|Y1,Y2) - H(X1|Y1)/2 - H(X2|Y2)/2（Y1,Y2 独立）。
    diag=True は同じ行番号どうし（同じ s の繊維の独立な写し）を A.w で平均する。"""
    La, Lb = A.M.shape[1], B.M.shape[1]; n = 1 << int(math.ceil(math.log2(La + Lb)))
    FA = np.fft.rfft(A.M, n, axis=1); FB = np.conj(np.fft.rfft(B.M, n, axis=1))
    if diag:                                   # 行のラベル（s の値）で突き合わせる
        _, ia, ib = np.intersect1d(A.y, B.y, return_indices=True); tot = 0.0; wsum = A.w[ia].sum()
        for i, j in zip(ia, ib):
            r = np.fft.irfft(FA[i] * FB[j] / (A.w[i] * B.w[j]), n); tot += A.w[i] * (-xlogx_sum(r[r > 1e-15]))
            tot -= A.w[i] * (H(A.M[i] / A.w[i]) + H(B.M[j] / B.w[j])) / 2
        return tot / wsum
    tot = 0.0
    for i in range(len(A.w)):
        r = np.fft.irfft(FA[i][None, :] * FB, n, axis=1); tot -= xlogx_sum(r[r > 1e-16])
    return tot + xlogx_sum(A.w) + xlogx_sum(B.w) - A.HXgY() / 2 - B.HXgY() / 2

def jvals(p1, p2):
    """D §1 の4つの J と、対応する和・繊維の量。系 4.2：d[X1-Y3;X2-Y4] + d[X1|X1-Y3;X2|X2-Y4] + J = 2k。"""
    k = rd(p1, p2); out = {"k": k}
    spec = {"J1": (p2, p1), "J2": (p1, p2), "J1p": (neg(p2), neg(p1)), "J2p": (neg(p1), neg(p2))}
    for nm, (y3, y4) in spec.items():
        s1, s2 = sub(p1, y3), sub(p2, y4); dsum = rd(s1, s2)
        A, B = fibre(p1, neg(y3)), fibre(p2, neg(y4)); dfib = cond_rd(A, B)
        out[nm] = 2 * k - dsum - dfib
        out[nm + "_parts"] = dict(dsum=dsum, dfib=dfib, Bsum=(H(s1) - H(p1) + H(s2) - H(p2)) / 2,
                                  Bfib=(A.IXY() + B.IXY()) / 2)
    return out
def j_conditions(p1, p2, eta, jv=None):
    jv = jv or jvals(p1, p2); k = jv["k"]; km = rd(p1, neg(p2)); d11, d22 = rd(p1, p1), rd(p2, p2)
    c = {"J1<=2ηk": 2 * eta * k - jv["J1"], "J2<=η(d11+d22)": eta * (d11 + d22) - jv["J2"],
         "J1'<=2ηk-": 2 * eta * km - jv["J1p"],
         "J2'<=2ηk+2η(2ηk-J1)/(1-η)": 2 * eta * k + 2 * eta * (2 * eta * k - jv["J1"]) / (1 - eta) - jv["J2p"]}
    return c, dict(km=km, d11=d11, d22=d22, SigmaJ=jv["J1"] + 2 * jv["J2"] + jv["J1p"] + 2 * jv["J2p"])

def dkb(p, q):
    """δ_KB(X,Y) = d[X;Y]+d[X;-Y] - H((X+Y) mod 2)（恒等式 (★)）。"""
    s = conv(p, q); x = s.xs(); pe = float(s.p[x % 2 == 0].sum()); HW = -sum(t * math.log(t) for t in (pe, 1 - pe) if t > 0)
    return rd(p, q) + rd(p, neg(q)) - HW

def stop_filter(p1, p2, eta=1 / 9, heavy=True, verbose=False):
    """返り値 dict：k, tests=[(名前, slack, bound)], filter_min, filter_worst, bound（最悪の対の上界の種類）,
    e2_slack, J_slack_min, J（値）, passes。heavy=False は繊維・終盤・J を省く（長い配列用）。"""
    k = rd(p1, p2); H1, H2 = H(p1), H(p2); T = []
    def add(name, dd, B1, B2, bound): T.append((name, dd + eta * (B1 + B2) - k, bound, dd, B1 + B2))
    pt = point()
    add("点質量×点質量(E2)", 0.0, H1 / 2, H2 / 2, "tri")
    add("X1×点質量", H1 / 2, 0.0, H2 / 2, "tri"); add("点質量×X2", H2 / 2, H1 / 2, 0.0, "tri")
    singles = [[], []]
    for i, p in enumerate((p1, p2)):
        m, sd = mean_sd(p); mode = p.lo + int(np.argmax(p.p))
        for gap in (1, 2, 3):
            for q in (0.1, 0.3, 0.5):
                singles[i].append((f"2点(gap={gap},q={q})", Dist(mode, np.eye(1, gap + 1, 0)[0] * (1 - q) + np.eye(1, gap + 1, gap)[0] * q)))
        ws = sorted(set([0.3, 0.5, 0.8, 1.0, 1.5] + [round(f * max(sd, 0.3), 4) for f in (0.2, 0.35, 0.5, 0.7, 0.85, 1.0, 1.2, 1.41, 2.0, 3.0)]))
        for w in ws:
            if w > 400: continue
            for c in (0.0, 0.5):
                singles[i].append((f"Gauss(w={w:g},c=平均+{c})", gauss(w, m + c, Rs=6.0)))
    for (n1, a), (n2, b) in zip(*singles):
        add(f"{n1}×同", rd(a, b), rd(p1, a), rd(p2, b), "tri")
    for n1, a in singles[0]: add(f"{n1}×X2", rd(a, p2), rd(p1, a), 0.0, "tri")
    for n2, b in singles[1]: add(f"X1×{n2}", rd(p1, b), 0.0, rd(p2, b), "tri")
    spec = {"差(3.1)型 X1-X~2,X2-X~1": (p2, p1), "差(3.2)型 X1-X~1,X2-X~2": (p1, p2),
            "和(3.1)型 X1+X~2,X2+X~1": (neg(p2), neg(p1)), "和(3.2)型 X1+X~1,X2+X~2": (neg(p1), neg(p2))}
    for nm, (y3, y4) in spec.items():
        s1, s2 = sub(p1, y3), sub(p2, y4); dd = rd(s1, s2)
        add(nm, dd, (H(s1) - H1) / 2, (H(s2) - H2) / 2, "lem5.2")
        add(nm + "[tri]", dd, rd(p1, s1), rd(p2, s2), "tri")
        add(nm + " 片側1", rd(s1, p2), (H(s1) - H1) / 2, 0.0, "lem5.2")
        add(nm + " 片側2", rd(p1, s2), 0.0, (H(s2) - H2) / 2, "lem5.2")
    sds = (mean_sd(p1)[1], mean_sd(p2)[1])
    for f in (-0.5, -0.7, -1.0, -1.5, 0.15, 0.25, 0.35, 0.5, 0.7, 1.0, 1.41, 2.0, 3.0):     # 負の値は絶対の幅 |f|
        c1, c2 = (max(0.4, f * sds[0]), max(0.4, f * sds[1])) if f > 0 else (-f, -f)
        if max(c1, c2) > 300: continue
        s1, s2 = conv(p1, gauss(c1, 0, 6.0)), conv(p2, gauss(c2, 0, 6.0))
        add(f"平滑化 X1+G({c1:.3g}) 片側", rd(s1, p2), (H(s1) - H1) / 2, 0.0, "lem5.2")
        add(f"平滑化 X2+G({c2:.3g}) 片側", rd(p1, s2), 0.0, (H(s2) - H2) / 2, "lem5.2")
        add(f"平滑化 両側 G({c1:.3g}),G({c2:.3g})", rd(s1, s2), (H(s1) - H1) / 2, (H(s2) - H2) / 2, "lem5.2")
    a, b = p1, p2                             # m 重の和：X1' = X1 + (独立な写しを X~2, X~1, ... と交互に)。lem5.2a：B = (H[X1']-H1)/2
    for t in range(1, 32):
        if max(len(a), len(b)) + max(len(p1), len(p2)) > 12000: break
        a = conv(a, p2 if t % 2 else p1); b = conv(b, p1 if t % 2 else p2)
        if t + 1 in (3, 4, 6, 8, 12, 16, 24, 32):
            add(f"{t + 1}重の和（交互）", rd(a, b), (H(a) - H1) / 2, (H(b) - H2) / 2, "lem5.2")
    if heavy:
        jv = jvals(p1, p2)
        for nm, key in zip(spec, ("J1", "J2", "J1p", "J2p")):
            pr = jv[key + "_parts"]; T.append((f"繊維の平均：{nm}", pr["dfib"] + eta * pr["Bfib"] - k, "lem5.1", pr["dfib"], pr["Bfib"]))
        jc, extra = j_conditions(p1, p2, eta, jv)
        for nm, v in jc.items(): T.append(("J条件 " + nm, v, "J(lem5.2+5.1)", None, None))
        A, B = fibre(p1, neg(p2)), fibre(p2, neg(p1))
        ia, ib = int(np.argmax(A.w)), int(np.argmax(B.w)); sA = max(1, int(mean_sd(Dist(0, A.w))[1]))
        for da in (0, 1, sA, 2 * sA):
            for db in (0, sA):
                if ia + da < len(A.w) and ib + db < len(B.w):
                    a, b = A.row(ia + da), B.row(ib + db)
                    add(f"個別の繊維(3.3) g=最頻+{da},g'=最頻+{db}", rd(a, b), rd(p1, a), rd(p2, b), "tri")
        r = sub(p1, p2); W, Wp = conv(p1, p1), conv(p2, p2); S = conv(r, r); HS = H(S)
        U = fibre(r, r)                       # (U|S)：U = X1-X2。 (X1-X~2|S) も同じ法則
        Um = CJ(-r.hi, U.M[:, ::-1]); Um.y = U.y          # (-U|S)：X2-X1（X2 の役）
        Wc = fibre(W, neg(Wp))                # (W|S)：W = X1+X~1, S = W - W'
        if True:
            BU1, BU2 = (HS - H1) / 2, (HS - H2) / 2
            BW1, BW2 = (HS + H(W) - H1 - H(Wp)) / 2, (HS + H(Wp) - H2 - H(W)) / 2
            for nm, (a, b, B1, B2) in {"終盤(U|S;V|S)": (U, U, BU1, BU2), "終盤(U|S;-U|S)": (U, Um, BU1, BU2),
                                       "終盤(U|S;W|S)": (U, Wc, BU1, BW2), "終盤(W|S;V|S)": (Wc, U, BW1, BU2),
                                       "終盤(W|S;-U|S)": (Wc, Um, BW1, BU2), "終盤(W|S;W|S)": (Wc, Wc, BW1, BW2)}.items():
                add(nm, cond_rd(a, b, diag=True), B1, B2, "lem7.1")
    for m in (2, 3, 4):
        A, B = modclass(p1, m), modclass(p2, m)
        if len(A.w) < 2 and len(B.w) < 2: continue
        add(f"mod {m} の平均", cond_rd(A, B), A.IXY() / 2, B.IXY() / 2, "lem5.1")
        add(f"mod {m} の平均 片側1", cond_rd(A, CJ(p2.lo, p2.p[None, :])), A.IXY() / 2, 0.0, "lem5.1")
        for i in range(len(A.w)):
            a = A.row(i); add(f"(X1|mod {m} 類{i})×X2", rd(a, p2), rd(p1, a), 0.0, "tri")
            for j in range(len(B.w)):
                b = B.row(j); add(f"mod {m} 類({i},{j})", rd(a, b), rd(p1, a), rd(p2, b), "tri")
    def core(p, q):
        c = np.cumsum(p.p); med = int(np.searchsorted(c, 0.5)); r = 0
        while p.p[max(0, med - r):med + r + 1].sum() < q and r < len(p): r += 1
        M = np.zeros((2, len(p))); M[0, max(0, med - r):med + r + 1] = p.p[max(0, med - r):med + r + 1]; M[1] = p.p - M[0]
        return CJ(p.lo, M)
    if min(len(p1), len(p2)) > 4:
        for q in (0.5, 0.8, 0.9, 0.95, 0.97, 0.99):
            A, B = core(p1, q), core(p2, q)
            if len(A.w) < 2 or len(B.w) < 2: continue
            a, b = A.row(0), B.row(0)
            add(f"芯(質量≥{q})×芯", rd(a, b), rd(p1, a), rd(p2, b), "tri"); add(f"芯(質量≥{q})×X2", rd(a, p2), rd(p1, a), 0.0, "tri")
            add(f"芯の指示変数での平均(質量≥{q})", cond_rd(A, B), A.IXY() / 2, B.IXY() / 2, "lem5.1")
    T.sort(key=lambda t: t[1]); worst = T[0]
    res = dict(k=k, H1=H1, H2=H2, tests=T, filter_min=worst[1], filter_worst=worst[0], bound=worst[2],
               e2_slack=eta * (H1 + H2) / 2 - k, passes=bool(worst[1] >= -1e-9), filter_set=FILTER_SET if heavy else FILTER_SET + "(light)")
    ec = [((k - t[3]) / t[4], t[0]) for t in T if t[3] is not None and t[4] > 1e-9]
    if heavy:
        km_ = rd(p1, neg(p2)); ec += [(jv["J1"] / (2 * k), "J1<=2ηk"), (jv["J2"] / (rd(p1, p1) + rd(p2, p2)), "J2<=η(d11+d22)"), (jv["J1p"] / (2 * km_), "J1'<=2ηk-")] if k > 1e-12 else []
    ec.sort(reverse=True); res["eta_crit"], res["eta_crit_test"] = (ec[0] if ec else (None, None))
    if heavy:
        res["J"] = {x: jv[x] for x in ("J1", "J2", "J1p", "J2p")}; res["J_slack_min"] = min(jc.values()); res["Jc"] = jc; res.update(extra)
    else:
        res["J_slack_min"] = None
    if verbose:
        for t in T[:8]: print(f"   {t[1]:+.5f}  [{t[2]}] {t[0]}")
    return res
