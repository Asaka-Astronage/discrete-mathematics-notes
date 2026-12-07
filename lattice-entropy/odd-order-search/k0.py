# k → 0 の谷。k の下限 KMIN を 1e-2 … 1e-5 と下げ、罰金を k の大きさに合わせて（5·KMIN·max(0,1−k/KMIN)²）比の最小を追う。
# 型 aabb（ν1=ν2, X1=X2）と abcd（4つとも自由）。破れ（η_thr<1）が k→0 の極限でだけ出るかを見る。
import numpy as np, json, math, sys, time
import os
from multiprocessing import Pool
from fp import *
from search import sample, FAMS, getG
from scipy.optimize import minimize
PAT = {"aabb": [0, 0, 1, 1], "abcd": [0, 1, 2, 3], "abab": [0, 1, 0, 1]}
def opt(G, base, pat, rng, KMIN, warm=None):
    N = G.N; idx = PAT[pat]; m = max(idx) + 1
    th = warm.copy() + rng.normal(size=m * N) * 0.02 if warm is not None else np.concatenate([np.log(b + rng.choice([1e-8, 1e-5, 1e-3])) + rng.normal(size=N) * rng.choice([0.0, 0.05, 0.3]) for b in base[:m]])
    def dists(t): return [sm(t[i * N:(i + 1) * N]) for i in range(m)]
    def fun(t, eta, T):
        Q = dists(t); P = [Q[i] for i in idx]; k, D, sA, A, gk, gD, gA = parts_grad(G, *P, T=T)
        u = max(0.0, 1 - k / KMIN); pen = 5 * KMIN * u * u; dpen = -10 * u; g = [np.zeros(N) for _ in range(m)]
        for i in range(4): g[idx[i]] += (1 + dpen) * gk[i] - eta * (gA[i] - gD[i])
        return (k - eta * (sA - D) + pen) / KMIN, np.concatenate([Q[j] * (g[j] - (Q[j] * g[j]).sum()) for j in range(m)]) / KMIN
    eta = 0.97; best = (float("inf"), None, None)
    for rd in range(5):
        T = [0.02, 0.005, 0.002, 0.001, 0.001][rd] * min(1, KMIN / 0.003) ** 0.5
        try: r = minimize(fun, th, args=(eta, T), jac=True, method="L-BFGS-B", bounds=[(-34, 34)] * (m * N), options={"maxiter": 300, "maxfun": 400, "ftol": 1e-14, "gtol": 1e-10})
        except Exception: break
        th = r.x; Q = dists(th); P = [Q[i] for i in idx]; t, k, D, A = eta_thr(G, P)
        if k >= 0.5 * KMIN and t < best[0]: best = (t, P, th.copy(), k, D, A)
        if k >= 0.5 * KMIN and t < eta - 1e-9: eta = t
        elif rd >= 1: break
    return best
def task(a):
    shape, pat, seed, budget = a; G = getG(shape); rng = np.random.default_rng(seed); out = []; warm = None
    for KMIN in [1e-2, 1e-3, 1e-4, 1e-5]:
        t0 = time.time(); best = (float("inf"), None, None); n = 0
        while time.time() - t0 < budget / 4:
            n += 1
            if warm is not None and n % 2 == 0: b = opt(G, None, pat, rng, KMIN, warm)
            else:
                fam = FAMS[rng.integers(len(FAMS))]; b = opt(G, [sample(G, fam, rng) for _ in range(4)], pat, rng, KMIN)
            if b[0] < best[0]: best = b
        if best[1] is not None: warm = best[2]
        out.append({"id": "%s:k0:pat=%s:KMIN=%g" % ("x".join(map(str, shape)), pat, KMIN), "shape": list(shape), "pat": pat, "KMIN": KMIN, "n": n, "arm": "cpu",
                    "eta_thr": best[0] if best[1] is not None else None, "k": best[3] if best[1] is not None else None, "D": best[4] if best[1] is not None else None, "A": best[5] if best[1] is not None else None,
                    "ds": [d.tolist() for d in best[1]] if best[1] is not None and KMIN in (1e-3, 1e-5) else None})
    return out
if __name__ == "__main__":
    budget = float(sys.argv[1]); tasks = [(tuple(int(c) for c in g.split("x")), pat, 5 + i, budget) for i, g in enumerate(sys.argv[2:]) for pat in ("aabb", "abcd", "abab")]
    res = []
    with Pool(int(os.environ.get("JOBS", "1"))) as pool:
        for r in pool.imap_unordered(task, tasks):
            res += r
            print("%-8s %s  " % ("x".join(map(str, r[0]["shape"])), r[0]["pat"]) + "  ".join("KMIN=%g: %s (k=%s, %d)" % (q["KMIN"], "%.5f" % q["eta_thr"] if q["eta_thr"] else "—", "%.2e" % q["k"] if q["k"] else "—", q["n"]) for q in r), flush=True)
            json.dump(res, open("k0-results.json", "w"))
