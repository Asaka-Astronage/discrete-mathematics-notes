import sys, json, math, numpy as np
from functools import reduce
from scipy.optimize import minimize
import lattice_laws as pk
LOG2 = math.log(2)
def H(a):
    a = a[a > 0]; return float(-(a * np.log(a)).sum())
def normalize(p):
    """dict{(x,):prob} か dict{x:prob} → (配列 Y の分布, g)。"""
    q = {}
    for k, v in p.items():
        k = k[0] if isinstance(k, tuple) else k
        if v > 0: q[k] = q.get(k, 0) + v
    ks = sorted(q); a = ks[0]
    if len(ks) == 1: return np.array([1.0]), 0
    g = reduce(math.gcd, [k - a for k in ks[1:]])
    arr = np.zeros((ks[-1] - a) // g + 1)
    for k, v in q.items(): arr[(k - a) // g] = v
    return arr / arr.sum(), g
def stats(y):
    s = np.convolve(y, y); t = np.convolve(y, y[::-1]); pe = y[0::2].sum(); w0 = pe * pe + (1 - pe) ** 2
    HW = H(np.array([w0, 1 - w0])); HX = H(y)
    return HX, HW, H(s) + H(t) - 2 * HX - HW
def ruz(y, z):
    return H(np.convolve(y, z[::-1])) - H(y) / 2 - H(z) / 2
def dg(s, m):
    R = int(12 * s) + 6; m = m - math.floor(m); x = np.arange(-R, R + 1); w = np.exp(-(x - m) ** 2 / (2 * s * s)); return w / w.sum()
def best_Z(y):
    HX = H(y); cands = [("point", HX / 2)]
    for k in (1, 2, 3):
        for p in np.linspace(0.01, 0.99, 99):
            z = np.zeros(k + 1); z[0] = 1 - p; z[k] = p
            cands.append((f"twopoint(gap={k},p={p:.2f})", ruz(y, z)))
    x = np.arange(len(y)); mu = float((x * y).sum()); sd = math.sqrt(max(float(((x - mu) ** 2 * y).sum()), 1e-4))
    f = lambda v: ruz(y, dg(math.exp(v[0]), v[1]))
    bestg = None
    for s0 in (0.5 * sd, sd, 2 * sd, 0.4):
        for m0 in (mu, mu + 0.5):
            r = minimize(f, [math.log(max(s0, 0.15)), m0], method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-13, "maxiter": 600})
            if bestg is None or r.fun < bestg.fun: bestg = r
    cands.append((f"dgauss(sigma={math.exp(bestg.x[0]):.8g},mu={bestg.x[1] - math.floor(bestg.x[1]):.8g})", float(bestg.fun)))
    return min(cands, key=lambda c: c[1])
rows = []
def add(id_, p, note=""):
    y, g = normalize(p)
    if g == 0:
        rows.append({"id": id_, "H_X": 0.0, "g": 0, "delta": 0.0, "half_H_W": 0.0, "best_Z": "point", "d_X_bestZ_upper": 0.0, "ratio": None, "null_reason": "点質量（両辺0）", "note": note}); return
    HX, HW, dl = stats(y); nm, d = best_Z(y)
    ok = dl > 1e-9
    rows.append({"id": id_, "H_X": HX, "g": g, "delta": dl, "half_H_W": HW / 2, "best_Z": nm, "d_X_bestZ_upper": d,
                 "ratio": (d - HW / 2) / dl if ok else None, "null_reason": "" if ok else "delta が浮動小数の誤差以下（等号の族か打ち切り Gauss）", "note": note})
G = lambda s, m=0.0: pk.gauss1(s, m)
def cv(p, q): return pk.conv(p, q)
for nm, p, note in pk.standard_suite():
    if len(next(iter(p))) == 1: add("suite:" + nm, p, note)
Y3 = pk.norm({(x,): 1.0 for x in (-1, 0, 1)})
add("Q1a:Y=unif{-1,0,1}", Y3); add("Q1a:Y+20B(1/2)", cv(Y3, {(0,): .5, (20,): .5}), "紙：δ=δ_Y+log2")
for t in (0.1, 0.01, 0.001): add(f"Q1b:2G3+dust(odd,t={t})", pk.mix([pk.scale(G(3.0), 2), {(1,): 1.0}], [1 - t, t]), "Λ が Z に跳ぶ")
for L in (20, 21):
    for t in (0.1, 0.03, 0.01, 0.003, 0.001): add(f"Q2:bimodal(1-t)G3+tG3(+{L}),t={t}", pk.mix([G(3.0), G(3.0, L)], [1 - t, t]))
for m in (1, 2, 3, 5): add(f"Q2:overlap(G3(-{m})+G3(+{m}))/2", pk.mix([G(3.0, -m), G(3.0, m)], [.5, .5]))
for eta in (0.1, 0.03, 0.01, 0.003): add(f"Q2:CFP(1-e)G2+eG8,e={eta}", pk.mix([G(2.0), G(8.0)], [1 - eta, eta]))
for s in (1.0, 3.0):
    for p_ in (0.5, 0.1, 0.01): add(f"Q2:G{s}+Bern({p_})", cv(G(s), {(0,): 1 - p_, (1,): p_}))
for t in (0.3, 0.1, 0.01, 0.001): add(f"Q2:latticemix(1-t)G3+t*2G3,t={t}", pk.mix([G(3.0), pk.scale(G(3.0), 2)], [1 - t, t]))
for s in (0.7, 1.0, 2.0):
    for e in (0.3, 0.1, 0.03, 0.01):
        g_ = G(s); add(f"Q2:paritytilt(G{s},eps={e})", pk.norm({k: v * (1 + e * (1 if k[0] % 2 == 0 else -1)) for k, v in g_.items()}), "偶奇で傾けた Gauss（浮動小数で見える範囲）")
for n in (3, 5, 10, 20): add(f"unif[0,{n})", pk.uniform_box(n))
for n in (4, 10, 40): add(f"binom({n},1/2)", pk.binom1(n))
for n, q in ((10, 0.2), (40, 0.1)): add(f"binom({n},{q})", {(k,): math.comb(n, k) * q ** k * (1 - q) ** (n - k) for k in range(n + 1)})
for lam in (0.5, 3.0): add(f"poisson({lam})", pk.norm({(k,): math.exp(-lam) * lam ** k / math.factorial(k) for k in range(60)}))
add("geometric(1/2)", pk.norm({(k,): 0.5 ** (k + 1) for k in range(50)}))
add("B4:Sidon unif{0,1,3,7,12,20}", pk.norm({(x,): 1.0 for x in (0, 1, 3, 7, 12, 20)}))
for nm, p, d in pk.hard_instances():
    for i in range(d):
        m = {}
        for k, v in p.items(): m[(k[i],)] = m.get((k[i],), 0) + v
        add(f"hard:{nm}:coord{i}", m)
json.dump({"rows": rows}, open("numbers_float.json", "w"), ensure_ascii=False, indent=1)
print("| id | H_X | g | δ | ½H(W) | best_Z | d上界 | 比 |\n|---|---:|---:|---:|---:|---|---:|---:|")
for r in rows:
    print(f"| {r['id']} | {r['H_X']:.4f} | {r['g']} | {r['delta']:.3e} | {r['half_H_W']:.4f} | {r['best_Z']} | {r['d_X_bestZ_upper']:.6f} | {('%.4g' % r['ratio']) if r['ratio'] is not None else 'null'} |")
