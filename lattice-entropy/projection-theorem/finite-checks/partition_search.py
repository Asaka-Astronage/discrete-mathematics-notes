# Candidate partitions for sparse laws. Optimized candidate costs are upper bounds.
# m^rob は候補（mod2, 2進付値, 恒等, 定数）＋1点移動の局所探索（複数の出発点）の最小＝inf の上界。|P|≤10 なら全分割（＝その台での inf）。
import math, sys, numpy as np; from pair_laws import *
rng = np.random.default_rng(7)
def local(pq, lab, sweeps=40):
    lab = np.unique(np.asarray(lab), return_inverse=True)[1].copy(); best = pq.F(lab); n = len(lab)
    for _ in range(sweeps):
        imp = False
        for i in range(n):
            cur = lab[i]
            for j in range(lab.max() + 2):
                if j == cur: continue
                lab[i] = j; v = pq.F(lab)
                if v < best - 1e-18: best = v; cur = j; imp = True
                else: lab[i] = cur
            lab = np.unique(lab, return_inverse=True)[1]
        if not imp: break
    return best, lab
def mrob(b, full_max=10, nrand=6):
    pq = PQtab(b); Ps = pq.Ps; n = len(Ps)
    starts = {'mod2': Ps % 2, 'v2cap2': np.array([v2c(x, 2) for x in Ps]), 'v2cap3': np.array([v2c(x, 3) for x in Ps]), 'id': np.arange(n), 'const': np.zeros(n, int), 'abs': np.abs(Ps)}
    best = min(pq.F(l) for l in starts.values()); how = 'cand'
    if n <= full_max:
        v = min(pq.F(np.array(l)) for l in set_partitions(n));
        if v < best: best = v
        how = 'full'
        return best, how
    for nm, l in list(starts.items()) + [(f'r{i}', rng.integers(0, 4, n)) for i in range(nrand)]:
        v, _ = local(pq, l)
        if v < best - 1e-18: best = v; how = 'local:' + nm
    return best, how
def row(name, p1, p2=None):
    q = Js(p1, p2); k = q['k']; m, how = mrob(q['b']); J3 = q['J1'] + q['J2'] + q['J3']
    print(f"{name:34s} ΣJ/k={q['SJ']/k:.3e} m^rob/k≤{m/k:.3e} m/ΣJ={m/q['SJ']:.3f} m/(J1+J2+J3)={m/J3:.3f} [{how}]", flush=True)
    return q['SJ']/k, m/q['SJ'], m/J3
which = sys.argv[1] if (len(sys.argv) > 1 and __name__ == "__main__") else None
if which == 'a':
    print('## ±1(t1), ±2(t2) の2助変数（対称）')
    for t1 in (3e-2, 1e-2, 1e-3):
        for r in (0.03, 0.1, 0.3, 1.0, 3.0):
            t2 = r * t1
            if 2*t1 + 2*t2 >= 0.5: continue
            row(f"t1={t1:.0e} t2={t2:.1e}", norm({0: 1-2*t1-2*t2, 1: t1, -1: t1, 2: t2, -2: t2}))
    print('## ±1(t), ±2(t^1.5) を t=0.012〜0.03 で')
    for t in (0.012, 0.015, 0.02, 0.03):
        row(f"t={t}", norm({0: 1-2*t-2*t**1.5, 1: t, -1: t, 2: t**1.5, -2: t**1.5}))
if which == 'b':
    print('## 非対称の塵 {−1: t2, 0, 1: t1}（|P|=9 で全分割）')
    for t1 in (1e-2, 1e-3, 1e-4):
        for r in (1e-1, 1e-2, 1e-3, 1e-4):
            row(f"t1={t1:.0e} t2={r*t1:.0e}", norm({0: 1-t1-r*t1, 1: t1, -1: r*t1}))
if which == 'c':
    print('## 3尺度 ±1(t), ±2(c t), ±4(c² t) の比を変える')
    for t in (1e-2, 3e-3):
        for c in (0.1, 0.3, 1.0):
            row(f"t={t:.0e} c={c}", norm({0: 1-2*t*(1+c+c*c), 1: t, -1: t, 2: c*t, -2: c*t, 4: c*c*t, -4: c*c*t}))
