import numpy as np, math, sys
def H(w): w = w[w > 0]; return float(-(w*np.log(w)).sum())
def herm4(t): return (t**4 - 6*t**2 + 3)/math.sqrt(24)
def law(s, R, eps):
    x = np.arange(-R, R+1); g = np.exp(-x**2/(2*s*s)); g /= g.sum()
    u = herm4(x/s); u -= (g*u).sum(); u /= math.sqrt((g*u*u).sum())
    p = g*(1 + eps*u); assert p.min() >= 0; return x, p/p.sum()
def quant(x1, p1, x2, p2):
    n1, n2 = len(x1), len(x2)
    A = x1[:, None, None, None]; B = x2[None, :, None, None]; C = x1[None, None, :, None]; D = x2[None, None, None, :]
    W = (p1[:, None, None, None]*p2[None, :, None, None]*p1[None, None, :, None]*p2[None, None, None, :]).ravel()
    sh = (n1, n2, n1, n2)
    P = np.broadcast_to(A - B + C - D, sh).ravel(); Q = np.broadcast_to(A - B - C + D, sh).ravel(); Z = np.broadcast_to(A + B - C - D, sh).ravel()
    off = int(max(abs(P).max(), abs(Q).max(), abs(Z).max())) ; base = 2*off + 1
    P = P + off; Q = Q + off; Z = Z + off
    def Hk(*vs):
        k = np.zeros_like(P)
        for v in vs: k = k*base + v
        return H(np.bincount(k, weights=W))
    pi = (P - off) % 2
    Hpi = H(np.bincount(pi, weights=W))
    m = Hk(P) + Hk(Q) - Hk(P, Q) - Hpi
    J3 = Hk(P, Z) + Hk(Q, Z) - Hk(P, Q, Z) - Hk(Z)
    return m, J3
s1, s2 = 3.0, 4.0
for R in (16, 20, 24):
    out = {}
    epsmax = 0.9/ max(abs(herm4(np.arange(-R, R+1)/s)).max() for s in (s1, s2))
    for e in (0.0, epsmax/4, -epsmax/4, epsmax/2, -epsmax/2):
        x1, p1 = law(s1, R, e); x2, p2 = law(s2, R, e); out[e] = quant(x1, p1, x2, p2)
    for k, nm in ((0, 'm'), (1, 'J3')):
        c = []
        for e in (epsmax/4, epsmax/2):
            c.append((out[e][k] + out[-e][k] - 2*out[0.0][k]) / (2*e*e))
        print("R=%d %s: c2(ε=%.2e)=%.5f  c2(ε=%.2e)=%.5f  base=%.2e" % (R, nm, epsmax/4, c[0], epsmax/2, c[1], out[0.0][k]), flush=True)
