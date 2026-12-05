"""A.2 を対 (U,−V)|S に使った式の両辺を実測（浮動小数）。左辺 = E_{z,s} Δ⁺(U|D1=z,S=s)。"""
import numpy as np, math, json
from measure import *
def lhs_bsg(q):
    u = q.form(U); z = q.form(D1); s = q.form(S)
    B = 8 * q.maxabs + 3; off = 4 * q.maxabs + 1
    key = ((z + off) * B + (s + off)) * B + (u + off)
    uq, inv = np.unique(key, return_inverse=True); pr = np.bincount(inv.ravel(), weights=q.W)
    grp = uq // B; uval = uq % B
    tot = 0.0
    order = np.argsort(grp, kind='stable'); grp = grp[order]; uval = uval[order]; pr = pr[order]
    bounds = np.flatnonzero(np.diff(grp)) + 1
    for g_u, g_p in zip(np.split(uval, bounds), np.split(pr, bounds)):
        ps = g_p.sum(); f = np.zeros(g_u.max() - g_u.min() + 1); f[g_u - g_u.min()] = g_p / ps
        tot += ps * (Hvec(np.convolve(f, f)) - Hvec(f))
    return tot
out = []
cases = [("iid:sigma=1", gauss(1, 9), gauss(1, 9)), ("iid:sigma=2", gauss(2, 14), gauss(2, 14)), ("iid:sigma=3", gauss(3, 18), gauss(3, 18)),
         ("widths:1,4", gauss(1, 8), gauss(4, 28)), ("tilt:2,0.5", gauss(2, 14, tilt=.5), gauss(2, 14, tilt=.5)),
         ("uniform:8", (np.arange(8), np.full(8, 1 / 8)), (np.arange(8), np.full(8, 1 / 8))),
         ("bern:0.1", (np.array([0, 1]), np.array([.9, .1])), (np.array([0, 1]), np.array([.9, .1]))),
         ("sidon6", (np.array([0, 1, 3, 7, 12, 20]), np.full(6, 1 / 6)), (np.array([0, 1, 3, 7, 12, 20]), np.full(6, 1 / 6))),
         ("dust:0.05", mixdust(3, 18, .05), mixdust(3, 18, .05))]
for name, p1, p2 in cases:
    q = Quad(p1, p2); r = measure(p1, p2, fib=False)
    L = lhs_bsg(q)
    R1 = q.H(D1, S) - q.H(Wf, S)
    sg = r['d11m'] + r['d22m'] - 2 * r['k']
    lossless = R1 + sg   # = H[D1|S]−H[U|S]
    print(f"{name:14s} k={r['k']:.5f} LHS={L:.5f} RHS(A.2)={r['bsg_rhs_UV']:.5f} J1={r['I_UV_S']:.2e} R1={R1:.5f} R2={r['R2']:.5f} Rbar={(R1+r['R2'])/2:.5f} base=H[D1|S]-H[U|S]={lossless:.5f} (LHS-base)/J1={(L-lossless)/r['I_UV_S'] if r['I_UV_S']>1e-6 else float('nan'):.3f}")
    out.append(dict(id=name, k=r['k'], bsg_lhs=L, bsg_rhs=r['bsg_rhs_UV'], J1=r['I_UV_S'], R1=R1, R2=r['R2'], base=lossless))
