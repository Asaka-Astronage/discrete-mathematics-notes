import sys, math, json, io, contextlib, numpy as np
import lattice_laws as pk
with contextlib.redirect_stdout(io.StringIO()):
    import sweep as sw
from scipy.optimize import minimize
import hessian_fn as hf
def hb(w): return 0.0 if w <= 0 or w >= 1 else -(w * math.log(w) + (1 - w) * math.log(1 - w))
def pe(a): return float(a[0::2].sum())
def dgz(s, m):
    R = 2 * (int(9 * s) + 4); x = np.arange(-R, R + 1); w = np.exp(-(x - m) ** 2 / (2 * s * s)); return w / w.sum()
def dpair(y, z):
    a, b = pe(y), pe(z)
    return sw.H(np.convolve(y, z)) + sw.H(np.convolve(y, z[::-1])) - sw.H(y) - sw.H(z) - hb(a * b + (1 - a) * (1 - b))
def star(y, z):
    a, b = pe(y), pe(z); return min(sw.ruz(y, z), sw.ruz(y, z[::-1])) - hb(a * b + (1 - a) * (1 - b)) / 2
def best_pair(y):
    x = np.arange(len(y)); mu = float((x * y).sum()); sd = math.sqrt(max(float(((x - mu) ** 2 * y).sum()), 1e-4))
    f = lambda v: dpair(y, dgz(math.exp(v[0]), v[1] - 2 * math.floor(v[1] / 2)))
    best = None
    for s0 in (0.5 * sd, sd, 2 * sd):
        for m0 in (mu, mu + 0.5, mu + 1):
            r = minimize(f, [math.log(max(s0, 0.15)), m0], method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-14, "maxiter": 800})
            if best is None or r.fun < best.fun: best = r
    s, m = math.exp(best.x[0]), best.x[1] - 2 * math.floor(best.x[1] / 2); z = dgz(s, m)
    cand = [(f"dgauss(sigma={s:.8g},mu={m:.8g})", float(best.fun), star(y, z), min(sw.ruz(y, z), sw.ruz(y, z[::-1])))]
    for q in np.linspace(0.02, 0.98, 49):
        z = np.array([1 - q, q]); cand.append((f"twopoint(gap=1,p={q:.2f})", dpair(y, z), star(y, z), min(sw.ruz(y, z), sw.ruz(y, z[::-1]))))
    z = np.array([1.0]); cand.append(("point", dpair(y, z), star(y, z), sw.ruz(y, z)))
    return min(cand, key=lambda c: c[1])
def pair_defect(p):
    y, g = sw.normalize(p)
    return 0.0 if g == 0 else max(best_pair(y)[1], 0.0) if best_pair(y)[1] > -1e-12 else best_pair(y)[1]
print("## run_suite：pair_defect(X) = min_{試した Z∈𝓔} δ_KB(X,Z)（等号の族で 0 になるべき量）")
pk.run_suite(pair_defect, "min_Z δ_KB(X,Z)", zero_on_equality=True, eq_tol=1e-6)
G = lambda s, m=0.0: pk.gauss1(s, m)
F = {}
for L in (20, 21):
    for t in (0.1, 0.01, 0.001): F[f"bimodal(1-t)G3+tG3(+{L}),t={t}"] = pk.mix([G(3.0), G(3.0, L)], [1 - t, t])
for m in (1, 2, 3, 5): F[f"overlap(G3(-{m})+G3(+{m}))/2"] = pk.mix([G(3.0, -m), G(3.0, m)], [.5, .5])
for e in (0.1, 0.01, 0.003): F[f"CFP(1-e)G2+eG8,e={e}"] = pk.mix([G(2.0), G(8.0)], [1 - e, e])
for s in (1.0, 3.0):
    for p_ in (0.5, 0.1): F[f"G{s}+Bern({p_})"] = pk.conv(G(s), {(0,): 1 - p_, (1,): p_})
for t in (0.1, 0.01, 0.001): F[f"latticemix(1-t)G3+t*2G3,t={t}"] = pk.mix([G(3.0), pk.scale(G(3.0), 2)], [1 - t, t])
for s in (0.7, 1.0, 2.0):
    for e in (0.1, 0.01, -0.1): F[f"paritytilt(G{s},eps={e})"] = pk.norm({k: v * (1 + e * (1 if k[0] % 2 == 0 else -1)) for k, v in G(s).items()})
for n in (3, 5, 20): F[f"unif[0,{n})"] = pk.uniform_box(n)
for n in (4, 10, 40): F[f"binom({n},1/2)"] = pk.binom1(n)
F["binom(40,0.1)"] = {(k,): math.comb(40, k) * .1 ** k * .9 ** (40 - k) for k in range(41)}
F["poisson(3.0)"] = pk.norm({(k,): math.exp(-3) * 3 ** k / math.factorial(k) for k in range(60)})
F["geometric(1/2)"] = pk.norm({(k,): 0.5 ** (k + 1) for k in range(50)})
F["Sidon unif{0,1,3,7,12,20}"] = pk.norm({(x,): 1.0 for x in (0, 1, 3, 7, 12, 20)})
F["fair bimodal G2(-40)+G2(+40)"] = pk.mix([G(2.0, -40), G(2.0, 40)], [.5, .5])
F["G3+dust"] = pk.mix([G(3.0), pk.norm({(s * 2 ** j,): 1.0 for j in range(4, 8) for s in (1, -1)})], [0.99, 0.01])
for e in (0.05, 0.01):
    g_ = G(3.0); F[f"G3*(1+e*h3),e={e}"] = pk.norm({k: v * max(1 + e * ((k[0] / 3) ** 3 - 3 * k[0] / 3), 1e-12) for k, v in g_.items() if abs(k[0]) <= 12})
    F[f"G3*(1+e*h4),e={e}"] = pk.norm({k: v * max(1 + e * ((k[0] / 3) ** 4 - 6 * (k[0] / 3) ** 2 + 3), 1e-12) for k, v in g_.items() if abs(k[0]) <= 12})
for n in (4, 8, 12):
    separated = pk.scale(pk.uniform_box(n), n*n)
    F[f"N^2U_N+G2,N={n}"] = pk.conv(separated, G(2.0))
wide_uniform = pk.norm({(x,): 1.0 for x in range(-200, 201)})
for t in (0.03, 0.003, 0.0003):
    F[f"(1-t)G3+t*unif[-200,200],t={t}"] = pk.mix([G(3.0), wide_uniform], [1-t, t])
rows = []
print("| 族 | δ(X,X) | min_Z δ(X,Z) 上界 | 比 pair | excess* | 比* | Z |\n|---|---:|---:|---:|---:|---:|---|")
for nm, p in F.items():
    y, g = sw.normalize(p); HX, HW, dl = sw.stats(y); zn, dp, st, d = best_pair(y); ok = dl > 1e-9
    rows.append({"id": "ext:pair:" + nm, "H_X": HX, "g": g, "delta": dl, "half_H_W": HW / 2, "best_Z": zn, "d_X_bestZ_upper": d,
                 "ratio": (d - HW / 2) / dl if ok else None, "null_reason": "" if ok else "delta が誤差以下",
                 "delta_pair_upper": dp, "ratio_pair": dp / dl if ok else None, "excess_star": st, "ratio_star": st / dl if ok else None})
    print(f"| {nm} | {dl:.3e} | {dp:.3e} | {(dp / dl if ok else float('nan')):.4f} | {st:.3e} | {(st / dl if ok else float('nan')):.4f} | {zn} |")
d = json.load(open("numbers_float.json")); d["rows"] = [r for r in d["rows"] if not r["id"].startswith("ext:pair:")] + rows
json.dump(d, open("numbers.json", "w"), ensure_ascii=False, indent=1)
print("## κ_max の細かい走査（無限小版、hessian と同じ計算）")
best = (0, None)
for sig in np.arange(0.25, 1.31, 0.05):
    for m in np.arange(0, 0.51, 0.05):
        k = hf.kappa(float(sig), float(m))["kappa_max"]
        if k > best[0]: best = (k, (round(float(sig), 2), round(float(m), 2)))
print("sup κ_max（σ∈[0.25,1.3], 中心∈[0,0.5]、刻み 0.05）=", best)
