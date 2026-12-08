# 第7回：結んだ型（aaaa・abab・aabb）の探索を族 g1〜g6 の出発点で。局所最適化は第6回の sym.opt（設定そのまま）。
# 使い方: search_tied.py <out.json> <並列数> <群:出発点の数:種の数[:上限秒]> ...
import numpy as np, json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "odd-order-search"))
from fp import *
from families import *
import sym
from multiprocessing import Pool
_G = {}
def getG(shape):
    if shape not in _G: _G[shape] = Grp(shape)
    return _G[shape]
def task(a):
    shape, pat, seed, nst, cap = a; G = getG(shape); rng = np.random.default_rng(seed); t0 = time.time(); n = 0; nlt = 0; best = (float("inf"), None); fin = []; bfam = ""
    while n < nst and time.time() - t0 < cap:
        fam = FAMS7[rng.integers(len(FAMS7))]; ds = start7(G, fam, rng); n += 1
        b = sym.opt(G, [ds[0], ds[2]] if rng.random() < 0.5 else [ds[2], ds[0]], pat, rng, KMIN=0.02 if n % 10 < 7 else 0.003)
        if b[1] is not None:
            fin.append(b[0]); nlt += b[0] < 1 - 1e-4
            if b[0] < best[0]: best = b; bfam = fam
    o = None
    if best[1] is not None:
        k, D, A = parts(G, *best[1]); i = int(A.argmin()); o = {"eta_thr": best[0], "k": best[2], "D": best[3], "A": best[4], "argminH_order": int(G.orders[i]), "from_fam": bfam, "ds": [d.tolist() for d in best[1]]}
    return {"shape": list(shape), "pat": pat, "seed": seed, "n": n, "n_opt": len(fin), "n_opt_lt1": int(nlt), "opt": o, "finals": np.round(np.sort(fin), 6).tolist(), "sec": time.time() - t0}
if __name__ == "__main__":
    out = sys.argv[1]; nproc = int(sys.argv[2]); tasks = []
    for spec in sys.argv[3:]:
        f = spec.split(":"); shape = tuple(int(c) for c in f[0].split("x")); cap = float(f[3]) if len(f) > 3 else 600
        for s in range(int(f[2])):
            for j, pat in enumerate(["aaaa", "abab", "aabb"]): tasks.append((shape, pat, 9000 + 100 * s + j + shape[0] + 17 * len(shape), int(f[1]), cap))
    tasks.sort(key=lambda a: -int(np.prod(a[0])) * a[3]); res = []; t0 = time.time()
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(task, tasks):
            res.append(r); o = r["opt"]
            print("%-9s %s 種 %d 出発点 %4d 最適化後 %s <1 %d/%d %.0fs（通算 %.0fs）" % ("x".join(map(str, r["shape"])), r["pat"], r["seed"], r["n"], "%.6f(k=%.4f,|H|=%d,%s)" % (o["eta_thr"], o["k"], o["argminH_order"], o["from_fam"]) if o else "—", r["n_opt_lt1"], r["n_opt"], r["sec"], time.time() - t0), flush=True)
            json.dump(res, open(out, "w"))
    print("done %.0fs" % (time.time() - t0))
