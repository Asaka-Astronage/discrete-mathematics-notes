import numpy as np, math
def H(w): w = w[w > 0]; return float(-(w*np.log(w)).sum())
def run(xs, w):
    n = len(xs); A, B, C, D = [g.ravel() for g in np.meshgrid(xs, xs, xs, xs, indexing='ij')]
    W = np.einsum('i,j,k,l->ijkl', w, w, w, w).ravel()
    P, Q, Z = A - B + C - D, A - B - C + D, A + B - C - D
    pi = P % 2; off = int(max(abs(P).max(), abs(Q).max(), abs(Z).max())); base = 2*off + 2
    P, Q, Z = P + off, Q + off, Z + off
    def Hk(*vs):
        k = np.zeros_like(P)
        for v in vs: k = k*base + v
        return H(np.bincount(k, weights=W))
    Hpi = H(np.bincount(pi, weights=W))
    m = Hk(P) + Hk(Q) - Hk(P, Q) - Hpi; x = Hk(P) + Hk(Z) - Hk(P, Z) - Hpi; y = Hk(Q) + Hk(Z) - Hk(Q, Z) - Hpi
    J3 = Hk(P, Z) + Hk(Q, Z) - Hk(P, Q, Z) - Hk(Z)
    return m, x, y, m - J3
for R in (11, 14):
    xg = np.arange(-R, R+1); g = np.exp(-xg**2/18.0); g /= g.sum()
    xs = np.concatenate([xg, [-32, -16, 16, 32]])
    m0, x0, y0, i0 = run(xs, np.concatenate([g, [0]*4]))
    print("R=%d 基準（塵なし）: m=%.2e ι=%.2e" % (R, m0, i0))
    for dl in (1e-2, 1e-3, 1e-4, 1e-5):
        w = np.concatenate([(1 - dl)*g, [dl/4]*4]); m, x, y, io = run(xs, w)
        G = lambda t: math.exp(-t*t/18.0)/ (math.sqrt(2*math.pi)*3)
        kl = (1-dl)*math.log(1-dl) + sum(dl/4*math.log((dl/4)/G(t)) for t in (-32, -16, 16, 32))
        print("  δ=%.0e m=%.3e x=%.3e y=%.3e ι=%.3e  ι/√(mxy)=%.2f  ι/m=%.3f  KL(X‖G)≈%.2e" % (dl, m, x, y, io, io/math.sqrt(m*x*y), io/m, kl), flush=True)
