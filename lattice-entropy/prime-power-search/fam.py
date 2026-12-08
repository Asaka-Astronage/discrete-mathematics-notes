# 問い2 の族：点質量の摂動・部分群の一様の摂動・離散 Gauss・乱数。各族の助変数の格子で比を測る。
import numpy as np, itertools, math
from ent import G as Gr, ratios, sm

def groups():
    return [((3,), 3), ((5,), 5), ((7,), 7), ((9,), 9), ((11,), 11), ((13,), 13), ((3, 3), 3), ((5, 5), 5)]

def gname(shape): return ("Z/%d" % shape[0]) if len(shape) == 1 else ("F%d^%d" % (shape[0], len(shape)))

def subgroups_simple(g):
    """族に使う部分群（一様の指示関数）：Z/9 の 3Z/9、F_p^2 の直線 y=0、全体。"""
    out = {"whole": np.ones(g.N) / g.N}
    if g.shape == (9,):
        u = np.zeros(9); u[[0, 3, 6]] = 1; out["3Z/9"] = u / 3
    if len(g.shape) == 2:
        u = np.array([1.0 if e[1] == 0 else 0.0 for e in g.el]); out["line"] = u / u.sum()
    return out

def family(g, fam):
    """(名前, 助変数, 分布) の列"""
    N = g.N; out = []
    gen = 1 if len(g.shape) == 1 else g.idx([1, 0])
    gen2 = 1 if len(g.shape) == 1 else g.idx([0, 1])
    if fam == "pm":   # (1-ε)δ0 + εδ_g、二点の摂動も
        for e in [1e-1, 1e-2, 1e-3, 1e-4, 1e-6, 1e-9]:
            a = np.zeros(N); a[0] = 1 - e; a[gen] += e; out.append(("pm1", e, a))
            b = np.zeros(N); b[0] = 1 - e; b[gen] += e / 2; b[(2 * gen) % N if len(g.shape) == 1 else gen2] += e / 2; out.append(("pm2", e, b))
    elif fam == "sub":  # (1-ε)U_H + ε·(H の外の点) か、(1-ε)U_H + εδ0（H=全体）
        for nm, u in subgroups_simple(g).items():
            for e in [0.3, 1e-1, 1e-2, 1e-3, 1e-4, 1e-6]:
                if nm == "whole":
                    a = (1 - e) * u; a[0] += e; out.append(("U_G+δ0", e, a))
                    a2 = u * (1 + e * np.cos(2 * np.pi * np.arange(N) / N)); a2 /= a2.sum(); out.append(("U_G*(1+εcos)", e, a2))
                else:
                    off = gen if u[gen] == 0 else gen2
                    a = (1 - e) * u; a[off] += e; out.append(("U_%s+δ_off" % nm, e, a))
    elif fam == "gauss":
        for s in [0.2, 0.3, 0.5, 0.7, 1.0, 1.5, 2.0, 3.0, 5.0]:
            z = np.zeros(N)
            for ax, m in enumerate(g.shape):
                c = np.minimum(g.el[:, ax], m - g.el[:, ax]).astype(float); z -= c ** 2 / (2 * s * s)
            out.append(("gauss", s, sm(z)))
            if len(g.shape) == 2:
                c = np.minimum(g.el[:, 0], g.shape[0] - g.el[:, 0]).astype(float); w = (g.el[:, 1] == 0)
                a = np.where(w, np.exp(-c ** 2 / (2 * s * s)), 0); out.append(("gauss_on_line", s, a / a.sum()))
    elif fam == "rand":
        rng = np.random.default_rng(7)
        for al in [0.05, 0.2, 1.0, 5.0]:
            for i in range(40):
                out.append(("dirichlet", al, rng.dirichlet(np.full(N, al))))
    return out
