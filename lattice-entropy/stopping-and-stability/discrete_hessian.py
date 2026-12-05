import numpy as np, math, json, sys
from scipy.linalg import eigh, null_space
from numpy.polynomial.hermite_e import hermeval
def setup(sig, m, tol=1e-15):
    K = int(math.ceil(abs(m) + sig * math.sqrt(2 * math.log(1 / tol)))) + 1
    xs = np.arange(-K, K + 1)
    g = np.exp(-(xs - m) ** 2 / (2 * sig * sig)); g /= g.sum()
    N = len(xs)
    X, Zg = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    S = (xs[X] + xs[Zg]).ravel(); Dd = (xs[X] - xs[Zg]).ravel(); W = np.mod(S, 2)
    p0 = np.outer(g, g).ravel()
    def condexp_matrix(lab):
        _, inv = np.unique(lab, return_inverse=True)
        k = inv.max() + 1
        wsum = np.bincount(inv, weights=p0, minlength=k)
        Pm = np.zeros((len(p0), len(p0)))  # dense is fine for N^2 <= ~1600
        for c in range(k):
            idx = np.where(inv == c)[0]
            Pm[np.ix_(idx, idx)] = p0[idx][None, :] / wsum[c]
        return Pm
    return xs, g, p0, S, Dd, W, condexp_matrix
def build(sig, m):
    xs, g, p0, S, Dd, W, cem = setup(sig, m)
    N = len(xs)
    PS, PD, PW = cem(S), cem(Dd), cem(W)
    I = np.eye(N * N)
    Res = I - PS - PD + PW
    Ex = np.kron(np.eye(N), np.ones((N, 1)))  # (N^2, N): u(x)
    Ez = np.kron(np.ones((N, 1)), np.eye(N))  # v(z)
    Lu, Lv = Res @ Ex, Res @ Ez
    Wt = p0[:, None]
    Muu = Lu.T @ (Wt * Lu); Muv = Lu.T @ (Wt * Lv); Mvv = Lv.T @ (Wt * Lv)
    return xs, g, Muu, Muv, Mvv
def Q(Muu, Muv, Mvv, u, v): return float(u @ Muu @ u + 2 * u @ Muv @ v + v @ Mvv @ v)
def kappa(sig, m):
    xs, g, Muu, Muv, Mvv = build(sig, m)
    N = len(xs)
    Sc = np.diag(1 / np.sqrt(g))
    Auu, Auv, Avv = Sc @ Muu @ Sc, Sc @ Muv @ Sc, Sc @ Mvv @ Sc
    xc = xs - (g * xs).sum()
    T = np.stack([np.sqrt(g), np.sqrt(g) * xc, np.sqrt(g) * xc ** 2], 1)  # tangent (incl. const) in a-coords
    Ctt = T.T @ Avv @ T
    Cut = Auv @ T
    Qeff = Auu - Cut @ np.linalg.pinv(Ctt) @ Cut.T
    Qself = Auu + Auv + Auv.T + Avv
    Bc = null_space(T.T)
    A1 = Bc.T @ Qeff @ Bc; B1 = Bc.T @ Qself @ Bc
    A1 = (A1 + A1.T) / 2; B1 = (B1 + B1.T) / 2
    evB = np.linalg.eigvalsh(B1)
    ev = eigh(A1, B1, eigvals_only=True)
    evfull = np.linalg.eigvalsh((Qself + Qself.T) / 2)
    return dict(sigma=sig, m=m, N=N, kappa_max=float(ev.max()), kappa_min=float(ev.min()),
                Bmin_on_complement=float(evB.min()), Qself_small_eigs=[float(e) for e in evfull[:4]])
def hermite_check(sig):
    xs, g, Muu, Muv, Mvv = build(sig, 0.0)
    out = {}
    for n in range(1, 9):
        c = np.zeros(n + 1); c[n] = 1
        h = hermeval(xs / sig, c); h = h - (g * h).sum(); h = h / math.sqrt((g * h * h).sum())
        q0 = Q(Muu, Muv, Mvv, h, 0 * h); qq = Q(Muu, Muv, Mvv, h, h)
        out[n] = dict(Q_h0=q0, Q_h0_theory=1 - 2 ** (1 - n), Q_hh=qq, Q_hh_theory=2 - 2 ** (2 - n) * (1 + (n % 2 == 0)))
    return out
def direct_dkb_check(sig):
    xs, g, Muu, Muv, Mvv = build(sig, 0.0)
    def H(v): v = v[v > 0]; return -(v * np.log(v)).sum()
    def dkb(p, q):
        s = np.convolve(p, q); d = np.convolve(p, q[::-1])
        pe = p[xs % 2 == 0].sum(); qe = q[xs % 2 == 0].sum(); w0 = pe * qe + (1 - pe) * (1 - qe)
        return H(s) + H(d) - H(p) - H(q) - H(np.array([w0, 1 - w0]))
    rng = np.random.default_rng(1)
    u = rng.standard_normal(len(xs)) * (np.abs(xs) < 3 * sig); u -= (g * u).sum()
    v = rng.standard_normal(len(xs)) * (np.abs(xs) < 3 * sig); v -= (g * v).sum()
    eps = 1e-4
    val = dkb(g * (1 + eps * u), g * (1 + eps * v)) / (0.5 * eps ** 2)
    return dict(direct=float(val), quad=Q(Muu, Muv, Mvv, u, v))
if __name__ == "__main__":
    res = {"direct": {}, "hermite": {}, "kappa": []}
    for sig in (1.0, 2.0): res["direct"][sig] = direct_dkb_check(sig)
    res["hermite"]["3.0"] = hermite_check(3.0)
    for sig in (0.3, 0.5, 0.6, 0.6175, 0.65, 0.7, 1.0, 1.5, 2.0, 3.0):
        for m in (0.0, 0.25, 0.5):
            res["kappa"].append(kappa(sig, m))
    print(json.dumps(res, indent=1))
