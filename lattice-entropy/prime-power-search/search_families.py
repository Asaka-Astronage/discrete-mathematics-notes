# 第7回 問い1・2：族 g1〜g6 の出発点＋第6回と同じ局所最適化（search.local_opt、設定そのまま）。出発点の数は族ごとに揃える。
# 使い方: search_families.py <out.json> <並列数> <群:出発点の数:種の数[:族,族]> ...
import numpy as np, json, math, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "odd-order-search"))
from fp import *
from families import *
import search
from multiprocessing import Pool
_G = {}
def getG(shape):
    if shape not in _G: _G[shape] = Grp(shape)
    return _G[shape]
def task(a):
    shape, fam, seed, nst, cap = a; G = getG(shape); rng = np.random.default_rng(seed); t0 = time.time()
    n = 0; nvalid = 0; braw = (float("inf"), None); bopt = (float("inf"), None); fin = []; nlt = 0
    while n < nst and time.time() - t0 < cap:
        ds = start7(G, fam, rng); n += 1; t, k, D, A = eta_thr(G, ds)
        if k > 1e-6 and t < float("inf"):
            nvalid += 1
            if t < braw[0]: braw = (t, ds, k, D, A)
        b = search.local_opt(G, ds, rng, 0.02 if n % 10 < 7 else 0.003)
        if b[1] is not None:
            fin.append(b[0]); nlt += b[0] < 1 - 1e-4
            if b[0] < bopt[0]: bopt = b
    def pack(b):
        if b[1] is None: return None
        k, D, A = parts(G, *b[1]); i = int(A.argmin())
        return {"eta_thr": b[0], "k": b[2], "D": b[3], "A": b[4], "argminH_order": int(G.orders[i]), "A_second": float(np.sort(A)[1]), "ds": [d.tolist() for d in b[1]]}
    return {"shape": list(shape), "fam": fam, "seed": seed, "n": n, "nvalid": nvalid, "n_opt": len(fin), "n_opt_lt1": int(nlt), "raw": pack(braw), "opt": pack(bopt),
            "finals": np.round(np.sort(fin), 6).tolist(), "sec": time.time() - t0}
if __name__ == "__main__":
    out = sys.argv[1]; nproc = int(sys.argv[2]); tasks = []
    for spec in sys.argv[3:]:
        f = spec.split(":"); shape = tuple(int(c) for c in f[0].split("x")); nst = int(f[1]); nseed = int(f[2]); fams = f[3].split(",") if len(f) > 3 else FAMS7
        cap = float(f[4]) if len(f) > 4 else 600
        for s in range(nseed):
            for fam in fams: tasks.append((shape, fam, 7000 + 100 * s + FAMS7X.index(fam) + 13 * len(shape) + shape[0], nst, cap))
    tasks.sort(key=lambda a: -int(np.prod(a[0])) * a[3]); res = []; t0 = time.time()
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(task, tasks):
            res.append(r); o = r["opt"]; w = r["raw"]
            print("%-9s %-4s 種 %d 出発点 %4d 生の最良 %s 最適化後 %s <1 %d/%d %.0fs（通算 %.0fs）" % ("x".join(map(str, r["shape"])), r["fam"], r["seed"], r["n"], "%.5f" % w["eta_thr"] if w else "—",
                  "%.6f(k=%.4f,|H|=%d)" % (o["eta_thr"], o["k"], o["argminH_order"]) if o else "—", r["n_opt_lt1"], r["n_opt"], r["sec"], time.time() - t0), flush=True)
            json.dump(res, open(out, "w"))
    print("done %.0fs" % (time.time() - t0))
