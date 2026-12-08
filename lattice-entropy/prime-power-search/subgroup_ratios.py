# 本題の補助（(a) の換算の鋭い例は剰余類に近いか）：Z/q で Rbd(X)=D[X^q]/d[X;X] と PFR の比 P(X)=min_H d[X;U_H]/d[X;X] を同時に測る。
# 疎な X（Rbd ≈ q）で P が小さいなら、(a) の q は「自明な場合の損」で、二分法で外せる見込みがある。
import sys, json, math
import numpy as np
from ent import G as Gr, ratios, H, convA, dil
import fam as F
def dd(g, a, b): return H(convA(g, a, dil(g, b, -1))) - 0.5 * H(a) - 0.5 * H(b)
rows = []
for q in [7, 11, 13]:
    g = Gr((q,)); subs = [np.eye(q)[0], np.ones(q) / q]   # Z/q（素数）の部分群は {0} と全体
    pool = []
    for fm in ["pm", "sub", "gauss", "rand"]: pool += [(fm + "/" + nm, a) for nm, _, a in F.family(g, fm)]
    rng = np.random.default_rng(3)
    for i in range(3000):
        a = rng.dirichlet(np.full(q, rng.choice([0.03, 0.1, 0.3, 1.0])))
        if rng.random() < 0.5: w = rng.choice([1e-3, 1e-2, 0.1]); b = pool[rng.integers(len(pool))][1]; a = (1 - w) * b + w * a
        pool.append(("mix", a))
    pts = []
    for nm, a in pool:
        Q = ratios(g, a, q)
        if Q["dUU"] < 1e-4: continue
        P = min(dd(g, a, u) for u in subs) / Q["dUU"]
        pts.append((Q["Rbd"], P, nm))
    pts = np.array([(x, y) for x, y, _ in pts])
    for thr in [0.3, 0.5, 0.7, 0.8]:
        sel = pts[:, 0] >= thr * (q - 1)
        mx = pts[sel, 1].max() if sel.any() else float("nan")
        print("q=%d  Rbd ≥ %.1f(q−1)：%4d 点、P の最大 %.3f" % (q, thr, sel.sum(), mx))
        rows.append({"id": "Z/%d:dichotomy:Rbd>=%.1f(q-1)" % (q, thr), "q": q, "ratio": float(mx) if sel.any() else None, "num": None, "den": None, "n": int(sel.sum()), "arm": "cpu"})
    print("q=%d  全体の P の最大 %.3f（Rbd %.3f のとき）" % (q, pts[:, 1].max(), pts[pts[:, 1].argmax(), 0]))
    rows.append({"id": "Z/%d:dichotomy:all" % q, "q": q, "ratio": float(pts[:, 1].max()), "Rbd_at": float(pts[pts[:, 1].argmax(), 0]), "n": len(pts), "arm": "cpu", "num": None, "den": None})
json.dump(rows, open(sys.argv[1], "w"), indent=1)
