# k → 0 の谷（型 aabb：ν1=ν2=a、X1=X2=b=(1−ε)δ+εq、q は対称な二点 ½(δ_g+δ_{−g})）の展開の点検。
# 紙：L=log(1/ε) として k = ε(L+1−2log2+2H(s)−H(q)) + O(ε²L)、A_{0}−D = ε(L+1+H(q)−2Δ) + O(ε²L)、Δ = CE(a∗q̌, a) − H(a)。
# 比 → 1、比−1 ≈ 2(Δ − log2 − H(q) + H(s))/L。対称な二点では 2(Δ − log 2)/L。Δ < log 2 かつ「全ての H で 2d[a;U_H] ≥ H(a)」なら小さい ε で比 < 1。
# H=<g> の条件は、g の向きの直線の上の条件つき分布 c について E[H(c)] ≤ ½ log p、Δ = E[Δ(c)]。よって Z/p だけの量
#   g(p) = min { E[Δ(c)] : E[H(c)] ≤ ½ log p }（c は Z/p の分布の混合）が log 2 以上なら、この谷は F_p^n の全ての n で比 < 1 を出さない。
import numpy as np, json, math, sys
from fp import *
from scipy.optimize import minimize
def Hh(c): c = c[c > 1e-300]; return float(-(c * np.log(c)).sum())
def Delta(c):
    p = len(c); m = 0.5 * (np.roll(c, 1) + np.roll(c, -1)) if p > 2 else np.roll(c, 1)
    return float(-(m * np.log(np.maximum(c, 1e-300))).sum()) - Hh(c)
rows = []
# (1) 展開の検算：Z/5 と Z/7 で a を固定し、ε を動かして 比 と 1 + 2(Δ−log2)/(L+1+log2−2Δ) を比べる
for p, a in [(5, [0.75052, 0.00775, 0.117, 0.117, 0.00775]), (7, None), (11, None)]:
    G = Grp((p,))
    if a is None:
        c = np.minimum(np.arange(p), p - np.arange(p)); a = np.exp(-c ** 2 / (2 * (0.42 if p == 7 else 0.8) ** 2))
    a = np.array(a) / np.sum(a); g = 2 if p == 5 else 1; D_ = 0.5 * sum(float(-(np.roll(a, sgn * g) * np.log(a)).sum()) for sgn in (1, -1)) - Hh(a)
    for eps in [1e-3, 1e-5, 1e-7, 1e-9]:
        b = np.zeros(p); b[0] = 1 - eps; b[g] = eps / 2; b[-g] = eps / 2
        t, k, D, A = eta_thr(G, [a, a, b, b]); L = math.log(1 / eps); pred = (L + 1 - math.log(2)) / (L + 1 + math.log(2) - 2 * D_)
        print("Z/%d ε=%g: 比=%.6f 展開=%.6f  k=%.3e  Δ=%.4f H(a)=%.4f（½log p=%.4f）" % (p, eps, t, pred, k, D_, Hh(a), 0.5 * math.log(p)))
        rows.append({"id": "Z/%d:k0_expansion:eps=%g" % (p, eps), "eta_thr": t, "predicted": pred, "k": k, "D": D, "A": A, "Delta": D_, "arm": "cpu"})
# (2) g(p)：二つの成分の混合で最小化（凸包は二点で足りる：制約が一つ）
rng = np.random.default_rng(0)
for p in [2, 3, 5, 7, 8, 9, 11, 13]:
    best = (float("inf"), None)
    def unpack(v): w = 1 / (1 + math.exp(-v[0])); return w, sm(v[1:1 + p]), sm(v[1 + p:])
    for it in range(300):
        v0 = np.concatenate([[rng.normal()], rng.normal(size=2 * p) * rng.choice([0.5, 2, 4])])
        f = lambda v: (lambda w, c1, c2: w * Delta(c1) + (1 - w) * Delta(c2))(*unpack(v))
        con = lambda v: (lambda w, c1, c2: 0.5 * math.log(p) - w * Hh(c1) - (1 - w) * Hh(c2))(*unpack(v))
        try: r = minimize(f, v0, constraints=[{"type": "ineq", "fun": con}], method="SLSQP", bounds=[(-25, 25)] * (2 * p + 1), options={"maxiter": 300, "ftol": 1e-12})
        except Exception: continue
        if con(r.x) > -1e-8 and r.fun < best[0]: best = (r.fun, r.x)
    w, c1, c2 = unpack(best[1])
    print("p=%d: sampled g(p)=%.5f  log2=%.5f  %s   重み %.3f, c1=%s, c2=%s" % (p, best[0], math.log(2), "sample below log 2" if best[0] < math.log(2) else "sample above log 2 (no certified lower bound)", w, np.round(c1, 4), np.round(c2, 4)))
    rows.append({"id": "Z/%d:k0_line:g" % p, "g": best[0], "log2": math.log(2), "w": w, "c1": c1.tolist(), "c2": c2.tolist(), "arm": "cpu"})
print(json.dumps(rows, ensure_ascii=False))
