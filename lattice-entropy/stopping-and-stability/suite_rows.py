import sys, json, math, numpy as np
import lattice_laws as pk
from four_inputs import quant
def arr(p):
    xs = sorted(k[0] for k in p); return np.array(xs), np.array([p[(x,)] for x in xs])
fam = [("点質量", {(0,): 1.0}), ("Bernoulli(0.1)", {(0,): .9, (1,): .1}), ("Bernoulli(0.5)", {(0,): .5, (1,): .5}),
       ("離散Gauss σ=0.7 平均0.3 (R=5)", pk.gauss1(0.7, 0.3, R=5)), ("離散Gauss σ=3 (R=14)", pk.gauss1(3.0, R=14)),
       ("2G（σ=3、偶数格子, R=14）", pk.scale(pk.gauss1(3.0, R=14), 2)),
       ("Sidon 一様 {0,1,3,7,12,20}", pk.norm({(x,): 1.0 for x in (0, 1, 3, 7, 12, 20)})),
       ("一様 {0..9}", pk.norm({(x,): 1.0 for x in range(10)})),
       ("Gauss σ=3(R=11)＋塵（±16,±32,±64 に計1%）", pk.mix([pk.gauss1(3.0, R=11), pk.norm({(s * 2 ** j,): 1.0 for j in range(4, 7) for s in (1, -1)})], [0.99, 0.01])),
       ("二峰（σ=2 を ±40、各 R=8）", pk.mix([pk.gauss1(2.0, -40, R=8), pk.gauss1(2.0, 40, R=8)], [0.5, 0.5])),
       ("CFP 型（0.97·G_2(R=8)＋0.03·G_12(R=30)）", pk.mix([pk.gauss1(2.0, R=8), pk.gauss1(12.0, R=30)], [0.97, 0.03]))]
rows = []
print("| 族 | k | ΣJ | J3 | m_π | ι | x_π | y_π | δ_KB(X,X) | e2_slack | ι⁺/ΣJ | ι/√(m x y) |\n|---|---|---|---|---|---|---|---|---|---|---|---|")
for nm, p in fam:
    x, w = arr(p); r = quant(x, w, x, w)
    rat = "%.3g" % (max(r['iota'], 0) / r['SigmaJ']) if r['SigmaJ'] > 1e-6 else "—"
    g = r['m_pi'] * r['x_pi'] * r['y_pi']
    tri = "%.3g" % (r['iota'] / math.sqrt(g)) if g > 1e-12 else "—"
    print("| %s | %.4f | %.3e | %.3e | %.3e | %+.3e | %.3e | %.3e | %.3e | %+.4f | %s | %s |" % (nm, r['k'], r['SigmaJ'], r['J3'], r['m_pi'], r['iota'], r['x_pi'], r['y_pi'], r['dKB_XX'], r['e2_slack'], rat, tri))
    row = dict(id="suite:%s" % nm, sigma=None, center=None, R=None, direction1="suite", direction2="suite", u_norm="raw", odd_part=None, eps=0.0,
               m_pi_base=r['m_pi'], c2_SigmaJ=None, c4_SigmaJ=None, c2_m=None, c4_m=None, sigma2=None)
    for kk in ('k', 'J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p', 'SigmaJ', 'm_pi', 'iota', 'dKB_XX', 'e2_slack', 'x_pi', 'y_pi'): row[kk] = r[kk]
    rows.append(row)
json.dump(dict(rows=rows), open("numbers_suite.json", "w"), indent=1, ensure_ascii=False)
