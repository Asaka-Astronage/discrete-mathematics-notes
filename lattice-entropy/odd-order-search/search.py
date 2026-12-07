# 有限群上の自由な4分布の探索。出発点の族ごとに、(i) 出発点そのままの η_thr、(ii) そこからの局所最適化（Dinkelbach：η を固定して
# k − η(softmin_H A_H − D) を L-BFGS で下げ、負なら η を比に更新）の η_thr を記録する。制約 k ≥ KMIN は罰金で入れる。
# 使い方: search.py <out.json> <秒/タスク> <並列数> <群:族,族,...|all> ...   例  3x3x3:all 9:all
import numpy as np, json, math, sys, time, itertools
from multiprocessing import Pool
from fp import *
from scipy.optimize import minimize
FAMS = ["ball", "shell", "subset", "union2", "cosetmix", "box", "deltaU", "gauss", "random"]
_G = {}
def getG(shape):
    if shape not in _G: _G[shape] = Grp(shape)
    return _G[shape]

def sample(G, fam, rng):
    N = G.N; el = G.el; sh = np.array(G.shape); wt = (el != 0).sum(1)
    def UH(i=None):
        i = rng.integers(G.nsub) if i is None else i
        return (G.labels[i] == 0).astype(float) / G.orders[i]
    def conv(a, b):
        r = np.real(np.fft.ifftn(np.fft.fftn(a.reshape(G.shape)) * np.fft.fftn(b.reshape(G.shape)))).ravel(); r = np.clip(r, 0, None); return r / r.sum()
    def shift(a):
        return a if rng.random() < 0.5 else conv(a, np.eye(N)[rng.integers(N)])
    if fam == "ball":
        r = rng.integers(0, G.r + 1); a = (wt <= r).astype(float)
        if rng.random() < 0.3: a = a + rng.uniform(0, 1) * (wt == r + 1)
        if rng.random() < 0.3: a = conv(a / a.sum(), UH())
    elif fam == "shell":
        a = np.exp(-rng.uniform(0.1, 6) * wt)
        if rng.random() < 0.3: a = np.exp(-rng.uniform(0.1, 3) * np.abs(wt - rng.integers(0, G.r + 1)))
    elif fam == "subset":
        u = UH(); S = np.nonzero(u)[0]; m = max(1, int(round(rng.uniform(0.2, 1) * len(S)))); a = np.zeros(N); a[rng.choice(S, m, replace=False)] = 1
    elif fam == "union2":
        w = rng.uniform(0.1, 0.9) if rng.random() < 0.5 else 0.5
        u1, u2 = UH(), UH(); a = (((u1 > 0) | (u2 > 0)).astype(float) if rng.random() < 0.5 else w * u1 + (1 - w) * u2)
    elif fam == "cosetmix":
        i = rng.integers(G.nsub); w = np.exp(rng.normal(size=G.nq[i]) * rng.choice([0.3, 1, 3]))
        if rng.random() < 0.4: w = w * (rng.random(G.nq[i]) < rng.uniform(0.2, 0.8)); w[rng.integers(G.nq[i])] += 1e-3
        a = w[G.labels[i]]
    elif fam == "box":
        rr = np.array([rng.integers(0, m) for m in G.shape]); a = np.all(el <= rr, axis=1).astype(float)
        if rng.random() < 0.5: a = conv(a / a.sum(), UH())
    elif fam == "deltaU":
        base = UH(0) if rng.random() < 0.5 else UH()   # δ か U_H
        e = rng.choice([0, 1e-3, 1e-2, 0.1, 0.3]); a = (1 - e) * base + e * sample(G, rng.choice(["random", "shell", "cosetmix", "box"]), rng)
    elif fam == "gauss":
        z = np.zeros(N)
        for ax, m in enumerate(G.shape):
            w = math.exp(rng.uniform(math.log(0.15), math.log(1.5 * m))); c = np.minimum(el[:, ax], m - el[:, ax]).astype(float); z = z - c ** 2 / (2 * w * w)
        a = np.exp(z)
        if rng.random() < 0.2: a = conv(a / a.sum(), UH())
    else:
        a = sm(rng.normal(size=N) * rng.choice([0.2, 0.5, 2, 5]))
    a = a / a.sum()
    return shift(a) if fam not in ("deltaU",) else a

def start(G, fam, rng):
    pat = rng.integers(0, 5); s = lambda: sample(G, fam, rng)
    if pat == 0: a = s(); ds = [a, a, a, a]
    elif pat == 1: a, b = s(), s(); ds = [a, b, a, b]           # ν1=X1, ν2=X2（(δ,U) の型）
    elif pat == 2: a, b = s(), s(); ds = [a, a, b, b]           # ν1=ν2, X1=X2
    elif pat == 3: ds = [s(), s(), s(), s()]
    else: a, b = s(), s(); ds = [a, b, b, a]
    return [d.copy() for d in ds]

def local_opt(G, ds, rng, KMIN, eta0=0.97, rounds=4, iters=120):
    N = G.N; fl = rng.choice([1e-8, 1e-5, 1e-3]); ns = rng.choice([0.0, 0.05, 0.3])
    th = np.concatenate([np.log(d + fl) + rng.normal(size=N) * ns for d in ds])
    def dists(t): return [sm(t[i * N:(i + 1) * N]) for i in range(4)]
    def fun(t, eta, T):
        P = dists(t); k, D, sA, A, gk, gD, gA = parts_grad(G, *P, T=T)
        pen = 200.0 * max(0.0, KMIN - k) ** 2; dpen = -400.0 * max(0.0, KMIN - k)
        f = k - eta * (sA - D) + pen; g = []
        for i in range(4):
            gp = (1 + dpen) * gk[i] - eta * (gA[i] - gD[i]); g.append(P[i] * (gp - (P[i] * gp).sum()))
        return f, np.concatenate(g)
    eta = eta0; best = (float("inf"), None)
    for rd in range(rounds):
        T = [0.05, 0.02, 0.005, 0.002][min(rd, 3)]
        try: r = minimize(fun, th, args=(eta, T), jac=True, method="L-BFGS-B", bounds=[(-30, 30)] * (4 * N), options={"maxiter": iters, "maxfun": int(iters * 1.3)})
        except Exception: break
        th = r.x; P = dists(th); t, k, D, A = eta_thr(G, P)
        if k >= 0.5 * KMIN and t < best[0]: best = (t, P, k, D, A)
        if k >= 0.5 * KMIN and t < eta - 1e-9: eta = t          # Dinkelbach の更新
        elif rd >= 1: break
    return best

def task(args):
    shape, fam, seed, budget, KMIN, do_opt = args
    G = getG(shape); rng = np.random.default_rng(seed); t0 = time.time()
    n = 0; nvalid = 0; braw = (float("inf"), None); bopt = (float("inf"), None); nlt = 0; finals = []
    while time.time() - t0 < budget:
        ds = start(G, fam, rng); n += 1
        t, k, D, A = eta_thr(G, ds)
        if k > 1e-6 and t < float("inf"):
            nvalid += 1
            if t < braw[0]: braw = (t, ds, k, D, A)
        if do_opt:
            b = local_opt(G, ds, rng, KMIN)
            if b[1] is not None:
                finals.append(b[0])
                if b[0] < 1 - 1e-4: nlt += 1
                if b[0] < bopt[0]: bopt = b
    return {"shape": list(shape), "fam": fam, "seed": seed, "KMIN": KMIN, "n": n, "nvalid": nvalid, "n_opt": len(finals), "n_opt_lt1": nlt,
            "raw": None if braw[1] is None else {"eta_thr": braw[0], "k": braw[2], "D": braw[3], "A": braw[4], "ds": [d.tolist() for d in braw[1]]},
            "opt": None if bopt[1] is None else {"eta_thr": bopt[0], "k": bopt[2], "D": bopt[3], "A": bopt[4], "ds": [d.tolist() for d in bopt[1]]},
            "finals_q": np.quantile(finals, [0, 0.1, 0.5]).tolist() if finals else None, "sec": time.time() - t0}

if __name__ == "__main__":
    out = sys.argv[1]; budget = float(sys.argv[2]); nproc = int(sys.argv[3]); tasks = []
    for spec in sys.argv[4:]:
        g, f = spec.split(":"); shape = tuple(int(c) for c in g.split("x")); fams = FAMS if f == "all" else f.split(",")
        for fam in fams:
            for j, KMIN in enumerate([0.02, 0.003]):
                tasks.append((shape, fam, 1000 * j + len(tasks), budget * (0.7 if j == 0 else 0.3), KMIN, True))
    t0 = time.time(); res = []
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(task, tasks):
            res.append(r); o = r["opt"]; w = r["raw"]
            print("%-10s %-9s KMIN=%.3f 出発点 %5d 生の最良 %s 最適化後の最良 %s （<1 の件数 %d/%d） %.0fs" % ("x".join(map(str, r["shape"])), r["fam"], r["KMIN"], r["n"],
                  "%.5f" % w["eta_thr"] if w else "—", "%.5f(k=%.4f)" % (o["eta_thr"], o["k"]) if o else "—", r["n_opt_lt1"], r["n_opt"], time.time() - t0), flush=True)
            json.dump(res, open(out, "w"))
    print("done %.0fs" % (time.time() - t0))
