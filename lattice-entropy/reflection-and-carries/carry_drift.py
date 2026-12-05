"""Z での (5.14) の「桁上がり」C と drift の数値（浮動小数、区分【数】）。
記号（GGMT 2404.02244 §5.2 を Z に、代表元 {0..m-1} で写す）:
  Y_ij (i,j in 0..m-1) iid ~ X（離散 Gauss 幅 sigma、|x|<=R で打ち切り）
  W=sum Y, Z1=sum i Y, Z2=sum j Y, Z3=sum r(i,j) Y, r=(-i-j) mod m, Z1+Z2+Z3 = m C, C=sum c_ij Y, c_ij=ceil((i+j)/m)
  k = D[X_I] = H(X^{*m}) - H(X)
  drift = 2(H[Z1+Z2|W] - H[Z3|W])   （iid のとき BSG の右辺 − δ* に等しい）
  H_C_given_W = H(W,C) - H(W)
同時分布は特性関数の積の逆 FFT（周期格子 N0 x N1、折り返しは 10 標準偏差の外）。
"""
import csv
import math
import sys
import time
import numpy as np

def gauss(sigma, R):
    x = np.arange(-R, R + 1); p = np.exp(-x.astype(float) ** 2 / (2 * sigma ** 2)); return x, p / p.sum()
def H(p):
    p = p[p > 1e-300]; return float(-(p * np.log(p)).sum())
def Hclean(p, thr=1e-17):
    p = p[p > thr]; return float(-(p * np.log(p)).sum())
def conv_pow(p, n):
    out = np.array([1.0])
    for _ in range(n): out = np.convolve(out, p)
    return out
def pow2(n):
    return 1 << int(math.ceil(math.log2(max(n, 8))))
def joint2(p, R, coefs, sdW, sdZ, T=10):
    """(W, Z) の同時分布、Z = sum coef*Y。coefs は m^2 個の整数の列。"""
    N1 = pow2(2 * T * sdZ + 8); N0 = min(N1, pow2(2 * T * sdW + 8)); r = N1 // N0
    # phi on grid 2 pi n / N1
    buf = np.zeros(N1, dtype=complex)
    xs = np.arange(-R, R + 1)
    np.add.at(buf, xs % N1, p.astype(complex))
    phi = np.fft.fft(buf)            # phi[n] = sum p(x) e^{-2 pi i n x/N1}
    a = np.arange(N0)[:, None] * r; b = np.arange(N1)[None, :]
    logacc = np.ones((N0, N1), dtype=complex)
    vals, cnt = np.unique(np.array(coefs), return_counts=True)
    for c, n in zip(vals, cnt):
        logacc *= phi[(a + int(c) * b) % N1] ** int(n)
    joint = np.fft.ifft2(logacc).real
    return joint
def cond_entropy(joint):
    """H(Z|W) = H(W,Z) - H(W)。行が W。"""
    j = np.where(joint > 1e-17, joint, 0.0)
    return Hclean(j.ravel()) - Hclean(j.sum(axis=1)), float(j.sum())
def eta_max(m):
    # 最終行 m(2+eta/2)*6m(2m+1)eta + 15 m^2 log2(m) eta <= 1 - eta を満たす最大の eta（論文の陽な定数だけ）
    lo, hi = 0.0, 1.0
    for _ in range(200):
        e = (lo + hi) / 2
        if m * (2 + e / 2) * 6 * m * (2 * m + 1) * e + 15 * m * m * math.log2(m) * e <= 1 - e: lo = e
        else: hi = e
    return lo

def row(sigma, m, Rmult):
    R = int(math.ceil(Rmult * sigma)) + 2
    x, p = gauss(sigma, R)
    HX = H(p)
    pm = np.zeros(m); np.add.at(pm, x % m, p); HXm = H(pm)
    k = H(conv_pow(p, m)) - HX
    I = [(i, j) for i in range(m) for j in range(m)]
    c = [math.ceil((i + j) / m) for i, j in I]
    r3 = [(-i - j) % m for i, j in I]
    assert all(i + j + r == m * cc for (i, j), r, cc in zip(I, r3, c))
    s = lambda co: sigma * math.sqrt(sum(t * t for t in co))
    sdW = sigma * m

    hC, mass1 = cond_entropy(joint2(p, R, c, sdW, s(c)))
    h12, mass2 = cond_entropy(joint2(p, R, [i + j for i, j in I], sdW, s([i + j for i, j in I])))
    h3, mass3 = cond_entropy(joint2(p, R, r3, sdW, s(r3)))
    h1, _ = cond_entropy(joint2(p, R, [i for i, j in I], sdW, s(r3)))
    drift = 2 * (h12 - h3)
    eta = eta_max(m)
    return dict(id=f"gauss:sigma={sigma:g}:m={m}", sigma=sigma, m=m, k=k, H_C_given_W=hC, H_X_mod_m=HXm,
                t_bound=2 * m * (2 * m + 1) * eta * k, drift=drift,
                eta=eta, H_X=HX, H_Z3_given_W=h3, H_Z1_given_W=h1, H_Z1pZ2_given_W=h12, R=R,
                mass_defect=max(abs(1 - mass1), abs(1 - mass2), abs(1 - mass3)))

if __name__ == "__main__":
    sig = [0.5, 1, 2, 3, 4, 5, 6, 8]; ms = [2, 3, 5, 8]
    summary = sys.stderr if "--csv" in sys.argv else sys.stdout
    columns = "sigma m R H_X k eta H_C_given_W H_X_mod_m drift drift_R12 trunc_diff".split()
    writer = csv.DictWriter(sys.stdout, fieldnames=columns, extrasaction="ignore", lineterminator="\n")
    if "--csv" in sys.argv:
        writer.writeheader()
    for m in ms:
        for sg in sig:
            t0 = time.time()
            a = row(sg, m, 8); b = row(sg, m, 12)
            a["trunc_diff"] = max(abs(a[q] - b[q]) for q in ("k", "H_C_given_W", "H_X_mod_m", "drift"))
            a["drift_R12"] = b["drift"]
            assert m * a["H_X"] < 2 * (1 - a["eta"]) * a["k"] / a["eta"]
            if "--csv" in sys.argv:
                writer.writerow(a)
            print(f"{a['id']:24s} k={a['k']:.6f} H(Xmodm)={a['H_X_mod_m']:.6f} logm-H={math.log(m)-a['H_X_mod_m']:.3e} H(C|W)={a['H_C_given_W']:.5f} drift={a['drift']:.8f} drift-log2={a['drift']-math.log(2):+.3e} t={a['t_bound']:.5f} H3|W-H1|W={a['H_Z3_given_W']-a['H_Z1_given_W']:+.1e} truncdiff={a['trunc_diff']:.1e} mass={a['mass_defect']:.1e} {time.time()-t0:.1f}s", file=summary, flush=True)
