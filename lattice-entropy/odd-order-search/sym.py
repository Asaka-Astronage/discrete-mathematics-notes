# 分布を結んだ（次元を落とした）探索。型 aaaa（4つとも同じ）、abab（ν1=X1=a, ν2=X2=b：(δ,U) の型）、aabb（ν1=ν2=a, X1=X2=b）。
# aaaa では η_thr = d/(2m − 2d)（d = d[ν;ν]、m = min_H d[ν;U_H]）で、η_thr < 1 ⇔ m > 1.5 d。
# 使い方: sym.py <out.json> <秒/タスク> <並列数> <群> ...
import numpy as np, json, math, sys, time, os
KM = float(os.environ.get('KMIN', 0.02)); PATS = os.environ.get('PATS', 'aaaa,abab,aabb').split(',')
from multiprocessing import Pool
from fp import *
from search import sample, FAMS, getG
from scipy.optimize import minimize
PAT = {"aaaa": [0, 0, 0, 0], "abab": [0, 1, 0, 1], "aabb": [0, 0, 1, 1]}
def opt(G, base, pat, rng, KMIN=0.02, eta0=0.97, rounds=4, iters=150):
    N = G.N; idx = PAT[pat]; m = max(idx) + 1; fl = rng.choice([1e-8, 1e-5, 1e-3]); ns = rng.choice([0.0, 0.05, 0.3])
    th = np.concatenate([np.log(b + fl) + rng.normal(size=N) * ns for b in base[:m]])
    def dists(t): return [sm(t[i * N:(i + 1) * N]) for i in range(m)]
    def fun(t, eta, T):
        Q = dists(t); P = [Q[i] for i in idx]; k, D, sA, A, gk, gD, gA = parts_grad(G, *P, T=T)
        pen = 200.0 * max(0.0, KMIN - k) ** 2; dpen = -400.0 * max(0.0, KMIN - k); g = [np.zeros(N) for _ in range(m)]
        for i in range(4): g[idx[i]] += (1 + dpen) * gk[i] - eta * (gA[i] - gD[i])
        return k - eta * (sA - D) + pen, np.concatenate([Q[j] * (g[j] - (Q[j] * g[j]).sum()) for j in range(m)])
    eta = eta0; best = (float("inf"), None)
    for rd in range(rounds):
        T = [0.05, 0.02, 0.005, 0.002][min(rd, 3)]
        try: r = minimize(fun, th, args=(eta, T), jac=True, method="L-BFGS-B", bounds=[(-30, 30)] * (m * N), options={"maxiter": iters, "maxfun": int(iters * 1.3)})
        except Exception: break
        th = r.x; Q = dists(th); P = [Q[i] for i in idx]; t, k, D, A = eta_thr(G, P)
        if k >= 0.5 * KMIN and t < best[0]: best = (t, P, k, D, A)
        if k >= 0.5 * KMIN and t < eta - 1e-9: eta = t
        elif rd >= 1: break
    return best
def task(a):
    shape, pat, seed, budget = a; G = getG(shape); rng = np.random.default_rng(seed); t0 = time.time(); n = 0; nlt = 0; best = (float("inf"), None); braw = float("inf"); fin = []
    while time.time() - t0 < budget:
        fam = FAMS[rng.integers(len(FAMS))]; base = [sample(G, fam, rng), sample(G, fam, rng)]; n += 1
        t, k, D, A = eta_thr(G, [base[i] for i in PAT[pat]])
        if k > 1e-6: braw = min(braw, t)
        b = opt(G, base, pat, rng, KMIN=KM)
        if b[1] is not None:
            fin.append(b[0]); nlt += b[0] < 1 - 1e-4
            if b[0] < best[0]: best = b
    return {"shape": list(shape), "pat": pat, "seed": seed, "KMIN": KM, "n": n, "n_opt": len(fin), "n_opt_lt1": int(nlt), "raw_best": braw,
            "opt": None if best[1] is None else {"eta_thr": best[0], "k": best[2], "D": best[3], "A": best[4], "ds": [d.tolist() for d in best[1]]},
            "finals_q": np.quantile(fin, [0, 0.1, 0.5]).tolist() if fin else None}
if __name__ == "__main__":
    out = sys.argv[1]; budget = float(sys.argv[2]); nproc = int(sys.argv[3]); tasks = []
    for g in sys.argv[4:]:
        shape = tuple(int(c) for c in g.split("x"))
        for pat in PATS: tasks.append((shape, pat, 77 + len(tasks), budget))
    res = []; t0 = time.time()
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(task, tasks):
            res.append(r); o = r["opt"]
            print("%-10s %s 出発点 %5d 生の最良 %.5f 最適化後の最良 %s （<1 の件数 %d/%d） 分位(0,10%%,50%%) %s %.0fs" % ("x".join(map(str, r["shape"])), r["pat"], r["n"], r["raw_best"],
                  "%.5f(k=%.4f)" % (o["eta_thr"], o["k"]) if o else "—", r["n_opt_lt1"], r["n_opt"], np.round(r["finals_q"], 4).tolist() if r["finals_q"] else None, time.time() - t0), flush=True)
            json.dump(res, open(out, "w"))
