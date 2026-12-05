import numpy as np, math, json
from scipy.optimize import minimize
def H(v): v = v[v > 1e-300]; return float(-(v * np.log(v)).sum())
class Dist:
    def __init__(s, lo, p): s.lo = lo; s.p = np.asarray(p, float) / np.sum(p)
    def pe(s):
        idx = np.arange(len(s.p)) + s.lo; return s.p[idx % 2 == 0].sum()
def dkb(X, Z):
    s = np.convolve(X.p, Z.p); d = np.convolve(X.p, Z.p[::-1])
    a, b = X.pe(), Z.pe(); w0 = a * b + (1 - a) * (1 - b)
    return H(s) + H(d) - H(X.p) - H(Z.p) - H(np.array([w0, 1 - w0]))
def gauss(sig, mu):
    R = int(12 * sig) + 3; c = int(round(mu)); xs = np.arange(c - R, c + R + 1)
    return Dist(c - R, np.exp(-(xs - mu) ** 2 / (2 * sig * sig)))
def conv(A, B): return Dist(A.lo + B.lo, np.convolve(A.p, B.p))
def unif(N, step=1): p = np.zeros(step * (N - 1) + 1); p[::step] = 1; return Dist(0, p)
def binom(n, q): return Dist(0, [math.comb(n, k) * q ** k * (1 - q) ** (n - k) for k in range(n + 1)])
def best(X):
    out = []
    pm = Dist(0, [1.0]); out.append((dkb(X, pm), "point"))
    for k in range(1, 7):
        for q in np.linspace(0.01, 0.99, 99):
            p = np.zeros(k + 1); p[0] = 1 - q; p[k] = q; out.append((dkb(X, Dist(0, p)), f"2pt k={k} q={q:.2f}"))
    mean = float((np.arange(len(X.p)) + X.lo) @ X.p)
    sd = math.sqrt(float(((np.arange(len(X.p)) + X.lo - mean) ** 2) @ X.p))
    cands = []
    for ls in np.linspace(math.log(0.2), math.log(max(3 * sd, 1.0)), 25):
        for fm in np.linspace(0, 1, 9)[:-1]:
            cands.append((dkb(X, gauss(math.exp(ls), math.floor(mean) + fm)), math.exp(ls), math.floor(mean) + fm))
    cands.sort()
    for v, s0, m0 in cands[:6]:
        r = minimize(lambda t: dkb(X, gauss(abs(t[0]) + 1e-3, t[1])), [s0, m0], method="Nelder-Mead", options=dict(xatol=1e-8, fatol=1e-13, maxiter=800))
        out.append((float(r.fun), f"gauss sig={abs(r.x[0])+1e-3:.4f} mu={r.x[1]:.4f}"))
    out.sort(key=lambda t: t[0]); return out[0]
G2 = gauss(2.0, 0.0)
fams = {"binom(4,1/2)": binom(4, .5), "binom(10,1/2)": binom(10, .5), "binom(40,0.1)": binom(40, .1),
        "CFP eta=0.01 (0.99G2+0.01G8)": None}
g8 = gauss(8.0, 0.0); g2 = gauss(2.0, 0.0)
lo = g8.lo; p = 0.01 * g8.p.copy(); off = g2.lo - lo; p[off:off + len(g2.p)] += 0.99 * g2.p; fams["CFP eta=0.01 (0.99G2+0.01G8)"] = Dist(lo, p)
for N in (4, 8, 12): fams[f"N^2 U_N + G2, N={N}"] = conv(unif(N, N * N), G2)
rows = []
for nm, X in fams.items():
    dxx = dkb(X, X); v, z = best(X)
    rows.append(dict(id=nm, delta_XX=dxx, min_found=v, best=z, ratio_upper=v / dxx))
    print(f"{nm:35s} δ(X,X)={dxx:.5g}  min_Z δ(X,Z)≤{v:.5g} ({z})  ratio≤{v/dxx:.4f}", flush=True)
