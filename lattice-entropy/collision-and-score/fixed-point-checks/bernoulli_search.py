"""Finite root and one-coordinate grid searches. Grid minima are diagnostic."""
from finite_laws import *
from bernoulli_grid import hb, conv, tau, grad, hess
from scipy.optimize import root
found = []
qs = [0.02, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45]
for eta_ in [1/9, 0.5, 0.9, 0.99, 1.25, 2.0]:
    sols = []
    for q1 in qs:
        for q2 in qs:
            for s1 in np.linspace(0.02, 0.98, 9):
                for s2 in np.linspace(0.02, 0.98, 9):
                    r = root(lambda v: grad(v, q1, q2, eta_), [s1, s2], method='hybr')
                    if r.success:
                        p1, p2 = r.x
                        if 1e-4 < p1 < 1-1e-4 and 1e-4 < p2 < 1-1e-4 and np.abs(grad((p1,p2), q1, q2, eta_)).max() < 1e-9:
                            k = hb(conv(p1, p2)) - 0.5*hb(p1) - 0.5*hb(p2)
                            if k > 1e-6: sols.append((q1, q2, round(p1, 5), round(p2, 5), k))
    uniq = sorted(set((a, b, c, d) for a, b, c, d, _ in sols))
    kmax = max([s[4] for s in sols], default=0)
    print(f"η={eta_:.3f}: k>0 の内点臨界点の数（参照 (q1,q2) 49 通り × 初期 81）= {len(uniq)}, 最大 k={kmax:.4g}", (uniq[:4] if uniq else ""))


pgrid=np.linspace(1e-6,1-1e-6,20001)
for eta in [1/9,0.5,0.9]:
    stats={'max':0,'saddle':0,'min':0,'coordmin':0}; ex=None
    for q1 in [0.02,0.05,0.1,0.2,0.3,0.4]:
        for q2 in [0.02,0.05,0.1,0.2,0.3,0.4]:
            seen=set()
            for s1 in np.linspace(0.03,0.97,8):
                for s2 in np.linspace(0.03,0.97,8):
                    r=root(lambda v:grad(v,q1,q2,eta),[s1,s2])
                    if not r.success: continue
                    p1,p2=r.x
                    if not(1e-4<p1<1-1e-4 and 1e-4<p2<1-1e-4): continue
                    if np.abs(grad(r.x,q1,q2,eta)).max()>1e-9: continue
                    k=hb(conv(p1,p2))-0.5*hb(p1)-0.5*hb(p2)
                    key=(round(p1,4),round(p2,4))
                    if k<1e-6 or key in seen: continue
                    seen.add(key)
                    ev=np.linalg.eigvalsh(hess(r.x,q1,q2,eta))
                    typ='min' if ev.min()>0 else ('max' if ev.max()<0 else 'saddle')
                    stats[typ]+=1
                    # 座標ごとの大域最小か（T2 の条件：X2 を固定して X1 を全体で最小化、逆も）
                    t0=tau(p1,p2,q1,q2,eta)
                    c1=tau(pgrid,p2,q1,q2,eta).min()>=t0-1e-12
                    c2=tau(p1,pgrid,q1,q2,eta).min()>=t0-1e-12
                    if c1 and c2:
                        stats['coordmin']+=1
                        if ex is None: ex=(q1,q2,p1,p2,k,ev)
    print(f"η={eta:.3f}: 型の数 {stats}  coordinate grid test, example: {ex}")
