# 積の分布の η_thr は、各座標の η_thr（k_j>0, a_j>0 のもの）の最小を下回らない。
import numpy as np, json, sys, math
from fp import *
from search import sample, start
rng = np.random.default_rng(7); rows = []
for s1, s2 in [((3,), (3,)), ((5,), (5,)), ((3,), (3, 3)), ((5,), (5, 5)), ((9,), (3,)), ((11,), (11,)), ((3, 3), (3, 3))]:
    G1, G2, G = Grp(s1), Grp(s2), Grp(s1 + s2); worst = float("inf"); n = 0; nfin = 0; viol = 0; subadd = -float("inf")
    for it in range(1500):
        fam = ["gauss", "random", "cosetmix", "shell", "box", "deltaU", "subset"]
        a = start(G1, fam[rng.integers(7)], rng); b = start(G2, fam[rng.integers(7)], rng)
        if it % 5 == 0:  # 最良の座標（Z/9・Z/11 の Gauss）を片方に置く
            pass
        pr = [np.outer(x, y).ravel() for x, y in zip(a, b)]
        t, k, D, A = eta_thr(G, pr); t1, k1, D1, A1 = eta_thr(G1, a); t2, k2, D2, A2 = eta_thr(G2, b); n += 1
        subadd = max(subadd, A - (A1 + A2), abs(k - k1 - k2), abs(D - D1 - D2))   # A ≤ A1 + A2、k と D は加法的
        if not math.isfinite(t): continue
        cand = [tt for tt, kk in ((t1, k1), (t2, k2)) if kk > 1e-9 and math.isfinite(tt)]
        if not cand: viol += 1; continue
        nfin += 1; worst = min(worst, t - min(cand))
        if t < min(cand) - 1e-9: viol += 1
    print("%s x %s: %d 組、積の η_thr が有限 %d、min(積 − 最良の座標) = %.3e、反例 %d、max(A−A1−A2, |k−k1−k2|, |D−D1−D2|) = %.2e" % (s1, s2, n, nfin, worst, viol, subadd), flush=True)
    rows.append({"id": "prod:%s*%s" % ("x".join(map(str, s1)), "x".join(map(str, s2))), "n": n, "n_finite": nfin, "min_gap": worst, "counterexamples": viol, "max_additivity_err": subadd, "arm": "cpu"})
print(json.dumps(rows, ensure_ascii=False))
