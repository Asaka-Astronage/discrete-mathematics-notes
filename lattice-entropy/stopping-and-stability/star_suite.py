import sys, math, numpy as np, io, contextlib
import lattice_laws as pk
with contextlib.redirect_stdout(io.StringIO()):
    import sweep as sw
from scipy.optimize import minimize
def hb(w): return 0.0 if w <= 0 or w >= 1 else -(w * math.log(w) + (1 - w) * math.log(1 - w))
def pe(a): return float(a[0::2].sum())
def dgz(s, m):   # 偶奇を保つため、配列の添字0が偶数になるよう R を偶数に
    R = 2 * (int(6 * s) + 4); x = np.arange(-R, R + 1); w = np.exp(-(x - m) ** 2 / (2 * s * s)); return w / w.sum()
def star(y, z):
    a, b = pe(y), pe(z); return sw.ruz(y, z) - hb(a * b + (1 - a) * (1 - b)) / 2
def excess_star(p):
    y, g = sw.normalize(p)
    if g == 0: return 0.0
    best = star(y, np.array([1.0]))
    for q in np.linspace(0.01, 0.99, 99): best = min(best, star(y, np.array([1 - q, q])))
    x = np.arange(len(y)); mu = float((x * y).sum()); sd = math.sqrt(max(float(((x - mu) ** 2 * y).sum()), 1e-4))
    f = lambda v: star(y, dgz(math.exp(v[0]), v[1] - 2 * math.floor(v[1] / 2)))
    for s0 in (0.5 * sd, sd, 2 * sd):
        for m0 in (mu, mu + 0.5, mu + 1):
            r = minimize(f, [math.log(max(s0, 0.15)), m0], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-13, "maxiter": 600}); best = min(best, float(r.fun))
    return best
def ratio_star(p):
    y, g = sw.normalize(p)
    if g == 0: return 0.0
    dl = sw.stats(y)[2]; return excess_star(p) / dl if dl > 1e-9 else 0.0
print("## run_suite: excess*（負は「不等式に余裕」の意味。警告の『負の値』は想定どおり）")
pk.run_suite(excess_star, "excess*")
print("## 表の族での excess*/δ")
for r in sw.rows:
    pass
print("## 別の格子・小さい台の比較分布（X = G_1、½H(W)=%.6f）" % (sw.stats(sw.dg(1.0, 0.0))[1] / 2))
y = sw.dg(1.0, 0.0)
def up(a, k):
    b = np.zeros((len(a) - 1) * k + 1); b[::k] = a; return b
res = {}
for k in (2, 3):
    res[f"Z: {k}Z 上の Gauss（幅 s·{k}）"] = min(sw.ruz(y, up(sw.dg(s, m), k)) for s in np.linspace(0.2, 4, 39) for m in np.linspace(0, 1, 11))
    res[f"Z: (1/{k})Z 上の Gauss"] = min(sw.ruz(up(y, k), sw.dg(s, m)) for s in np.linspace(0.3, 8, 78) for m in np.linspace(0, 1, 11))
res["Z: 2点（任意の間隔、紙の下界 (H(X)−log2)/2）"] = (sw.H(y) - math.log(2)) / 2
res["Z: 点質量 H(X)/2"] = sw.H(y) / 2
res["Z: Z 上の Gauss、|eta|≥0.05 または 中心が 0.05 以上ずれる（格子走査）"] = min(sw.ruz(y, sw.dg(math.exp(e), m)) for e in np.linspace(-2.5, 2.5, 201) for m in np.linspace(0, 0.5, 51) if abs(e) >= 0.05 or m >= 0.05)
for k, v in res.items(): print(f"| {k} | d = {v:.6f} | 超過 {v - sw.stats(y)[1] / 2:+.3e} |")
