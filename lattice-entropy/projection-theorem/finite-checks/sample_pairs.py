import math, numpy as np; from pair_laws import *
def gauss(s, R): return norm({x: math.exp(-x*x/(2*s*s)) for x in range(-R, R+1)})
def two_g_bern(s, R, t):
    g = gauss(s, R); p = {}
    for x, v in g.items(): p[2*x] = p.get(2*x, 0) + v*(1-t); p[2*x+1] = p.get(2*x+1, 0) + v*t
    return p
def report(name, p1, p2=None, extra_labs=()):
    q = Js(p1, p2); k = q['k']; pq = PQtab(q['b']); Ps = pq.Ps
    labs = {'mod2': Ps % 2, 'v2cap2': np.array([v2c(x, 2) for x in Ps]), 'id': np.arange(len(Ps)), 'const': np.zeros(len(Ps), int)}
    labs.update(dict(extra_labs))
    vals = {n: pq.F(l) for n, l in labs.items()}
    best = min(vals, key=vals.get)
    J3sum = q['J1'] + q['J2'] + q['J3']
    print(f"{name}: k={k:.4f} ΣJ={q['SJ']:.3e} ΣJ/k={q['SJ']/k:.3e} J1,J2,J3={q['J1']:.2e},{q['J2']:.2e},{q['J3']:.2e} J1',J2'={q['J1p']:.2e},{q['J2p']:.2e} "
          f"m^Z={vals['mod2']:.3e} candidate(best={best})={vals[best]:.3e} candidate/k={vals[best]/k:.3e} candidate/ΣJ={vals[best]/max(q['SJ'],1e-300):.3f} candidate/(J1+J2+J3)={vals[best]/max(J3sum,1e-300):.3f} |P|={len(Ps)}", flush=True)
    return q, pq, vals
print("## 2G_σ+Bern(t)（σ=1.5, R=9）")
for t in (1e-3, 1e-4): report(f"2G1.5+Bern({t})", two_g_bern(1.5, 9, t))
print("## 2G_σ+Bern(t)（σ=1.2, R=int(6σ)+2=9）")
for t in (1e-1, 1e-2, 1e-3, 1e-4): report(f"2G1.2+Bern({t})", two_g_bern(1.2, 9, t))
print("## (a) 塵の族")
for t in (1e-3, 1e-5): report(f"{{0,±1,±2}} t={t}", norm({0: 1-4*t, 1: t, -1: t, 2: t, -2: t}))
for t in (1e-2, 1e-3, 1e-5): report(f"±1(t),±2(t^1.5) t={t}", norm({0: 1-2*t-2*t**1.5, 1: t, -1: t, 2: t**1.5, -2: t**1.5}))
for t in (1e-2, 1e-5): report(f"{{0,±1}} t={t}", norm({0: 1-2*t, 1: t, -1: t}))
print("## (e) 塵の対 {0,1}(t) と {0,−1}(t)")
for t in (1e-2, 1e-3, 1e-5): report(f"pair t={t}", {0: 1-t, 1: t}, {0: 1-t, -1: t})
print("## 片側の塵 {0,1,2}")
for t in (1e-2, 1e-4, 1e-6): report(f"{{0,1,2}} t={t}", norm({0: 1-2*t, 1: t, 2: t}))
print("## Sidon {5^j}")
for n in (4, 6):
    p = {5**j: 1.0/n for j in range(n)}; q = Js(p); k = q['k']
    # δ^rob[X;X'] の f=恒等の値 = H(a|b)
    ab = {}
    for x in p:
        for y in p: ab[(x+y, x-y)] = ab.get((x+y, x-y), 0) + p[x]*p[y]
    Hab = ent(list(ab.values())); bl = {}
    for (a, b), w in ab.items(): bl[b] = bl.get(b, 0) + w
    print(f"Sidon n={n}: k={k:.4f} (1−1/n)log n={(1-1/n)*math.log(n):.4f} H(a|b)={Hab-ent(list(bl.values())):.4f} (log n)/n={math.log(n)/n:.4f} ΣJ/k={q['SJ']/k:.3f}")
