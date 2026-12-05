import sys, json, math, numpy as np
from pair_entropy import *
rows = []
def add(id_, regime, q, names=('const', 'id', 'mod2', 'abs'), extra=None, note=None):
    J = q.allJ(); n, v, tab = q.best(names, extra); k = J['k']
    r = dict(id=id_, regime=regime, **{x: J[x] for x in ('k', 'J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p', 'sumJ')})
    ok = k > 1e-9
    r['sumJ_over_k'] = J['sumJ'] / k if ok else None; r['f'] = n; r['m_rob_upper'] = v
    r['m_rob_over_k'] = v / k if ok else None
    if not ok: r['null_reason'] = 'k が誤差以下'
    r['F_table'] = tab; r['IPQ'] = q.IPQ(); r['HX'] = q.HX
    if note: r['note'] = note
    rows.append(r)
    print(f"{id_:34s} {regime:5s} k={k:.4g} ΣJ/k={J['sumJ']/k:.3e} J1={J['J1']:.3e} J2={J['J2']:.3e} J3={J['J3']:.3e} J1'={J['J1p']:.3e} J2'={J['J2p']:.3e} f={n} m/k={v/k:.3e} I(P:Q)/k={q.IPQ()/k:.3f} | " + ' '.join(f"{a}:{b/k:.2e}" for a, b in tab.items()), flush=True)
    return r
Zn = ('const', 'id', 'mod2', 'abs', 'v2cap2')
which = sys.argv[1] if len(sys.argv) > 1 else 'all'
if which in ('all', 'k0'):
    for t in (1e-2, 1e-3, 1e-4): add(f"dust_sym{{0,+-1}} t={t:g}", 'k0', Quad([0, 1, -1], [1 - 2 * t, t, t]), Zn)
    for t in (1e-2, 1e-4): add(f"dust_one{{0,1,2}} t={t:g}", 'k0', Quad([0, 1, 2], [1 - 2 * t, t, t]), Zn)
    for t in (1e-2, 1e-4): add(f"dust_{{0,+-1,+-2}} t={t:g}", 'k0', Quad([0, 1, -1, 2, -2], [1 - 4 * t, t, t, t, t]), Zn)
    for N in (6, 12):
        for t in (1e-1, 1e-2, 1e-3):
            pts = np.vstack([np.zeros((1, N), int), np.eye(N, dtype=int)])
            add(f"dust_free N={N} t={t:g}", 'k0', Quad(pts, [1 - t] + [t / N] * N))
    x, w = dgauss(0.35, 3); add("narrowG sigma=0.35", 'k0', Quad(x, w), Zn)
if which in ('all', 'k1'):
    for s, R in ((0.8, 7), (1.0, 8), (1.5, 10)):
        x, w = dgauss(s, R); add(f"G sigma={s}", 'k1', Quad(x, w), Zn)
    for t in (1e-1, 1e-2, 1e-3):
        x, w = dgauss(1.2, 7); x2, w2 = convZ(2 * x, w / w.sum(), [0, 1], [1 - t, t]); add(f"2G_1.2+Bern({t:g})", 'k1', Quad(x2, w2), Zn)
    for e in (0.4, 0.2, 0.1):
        x, w = dgauss(3.0, 13); add(f"G_3*(1+{e}cos(2pi x/3))", 'k1', Quad(x, w * (1 + e * np.cos(2 * np.pi * x / 3))), Zn)
    x, w = dgauss(1.5, 8); x2, w2 = convZ(x, w / w.sum(), [0, 1], [.5, .5]); add("G_1.5+Bern(1/2)", 'k1', Quad(x2, w2), Zn)
    add("binom16", 'k1', Quad(np.arange(17), [math.comb(16, j) for j in range(17)]), Zn)
    add("unif12", 'k1', Quad(np.arange(12), np.ones(12)), Zn)
if which in ('all', 'kinf'):
    for N in (4, 8, 16, 24):
        add(f"free_unif N={N}", 'kinf', Quad(np.eye(N, dtype=int), np.ones(N)))
    x, w = dgauss(0.8, 2); pts = np.array([(a, b) for a in x for b in x]); ww = np.array([u * v for u in w for v in w])
    r2 = add("G_0.8(R=2) x G_0.8(R=2) [=G_w+17G_s の模型 Z^2]", 'kinf', Quad(pts, ww))
    x, w = dgauss(1.0, 8); q = Quad(x, w); J = q.allJ(); F2 = q.F(q.fl('mod2'))
    for r in (4, 16, 64):
        rows.append(dict(id=f"product (G_1)^{r} [成分からの加法性、紙]", regime='kinf', k=r * J['k'], **{x_: r * J[x_] for x_ in ('J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p', 'sumJ')},
                         sumJ_over_k=J['sumJ'] / J['k'], f='mod2 (Z^r の座標ごとの偶奇)', m_rob_upper=r * F2, m_rob_over_k=F2 / J['k']))
json.dump({"rows": rows}, open(f'numbers_{which}.json', 'w'), ensure_ascii=False, indent=1)
