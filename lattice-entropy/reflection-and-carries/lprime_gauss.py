"""(L′) の線形の形の検査：相関 ρ<0 の離散 Gauss の (A,B)。比 (左辺−括弧)/I。浮動小数。半径2通り。
後半：F_2^3 で (L)（独立）を乱数で検査。"""
import numpy as np, json
def H(w):
    w = w[w > 1e-300]; return float(-(w * np.log(w)).sum())
def terms(P):   # P[a,b]、添字は 0..n-1（平行移動は無関係）
    m, n = P.shape; pa = P.sum(1); pb = P.sum(0); lhs = 0.0; pz = np.zeros(m + n - 1)
    for z in range(m + n - 1):
        lo = max(0, z - n + 1); hi = min(m - 1, z)
        f = P[np.arange(lo, hi + 1), z - np.arange(lo, hi + 1)]; s = f.sum(); pz[z] = s
        if s > 1e-300: f = f / s; lhs += s * (H(np.convolve(f, f)) - H(f))
    base = H(pz) - 0.5 * H(pa) - 0.5 * H(pb); I = H(pa) + H(pb) - H(P.ravel())
    prod = H(np.convolve(pa, pb)) - 0.5 * H(pa) - 0.5 * H(pb)   # d[A;−B]（積の結合）
    return lhs, base, I, prod
rows = []
for sigma in (2.0, 3.0):
    for rho in (-0.4, -0.2, -0.1, -0.05, 0.1):
        for Rm in (6, 8):
            R = int(Rm * sigma); x = np.arange(-R, R + 1)
            Q = (x[:, None] ** 2 - 2 * rho * x[:, None] * x[None, :] + x[None, :] ** 2) / (2 * sigma ** 2 * (1 - rho ** 2))
            P = np.exp(-Q); P /= P.sum(); l, b, I, pr = terms(P)
            rows.append(dict(sigma=sigma, rho=rho, R=R, lhs=l, base=b, I=I, dprod=pr, ratio=(l - b) / I, ratio_prod=(l - pr) / I))
            print(f"sigma={sigma} rho={rho:+.2f} R={R}: LHS={l:.6f} 括弧={b:.6f} I={I:.6f} (LHS−括弧)/I={(l-b)/I:.3f}  d_prod={pr:.6f} (LHS−d_prod)/I={(l-pr)/I:.4f}  連続の予想 1/|ρ|≈{(-np.log(1+rho)/2)/(-np.log(1-rho**2)/2):.3f}")
# F_2^3 の (L)
rng = np.random.default_rng(0); worst = -1e9
def xconv(f, g):
    h = np.zeros(8)
    for i in range(8):
        for j in range(8): h[i ^ j] += f[i] * g[j]
    return h
for it in range(4000):
    a = rng.random(8) ** rng.integers(1, 6); b = rng.random(8) ** rng.integers(1, 6)
    if rng.random() < 0.4: a[rng.random(8) < 0.5] = 0; a[0] += 1e-3
    if rng.random() < 0.4: b[rng.random(8) < 0.5] = 0; b[0] += 1e-3
    a /= a.sum(); b /= b.sum(); pz = xconv(a, b); lhs = 0.0
    for z in range(8):
        f = np.array([a[i] * b[i ^ z] for i in range(8)]); s = f.sum()
        if s > 1e-300: f /= s; lhs += s * (H(xconv(f, f)) - H(f))
    worst = max(worst, lhs - (H(pz) - 0.5 * H(a) - 0.5 * H(b)))
print("F_2^3 の (L)：乱数 4000 例、走査の最大 左辺−右辺 =", worst)
