"""Grid quadrature of the referenced entropy functional for a clipped Hermite perturbation."""
import sys
import numpy as np

dx = float(sys.argv[1]) if len(sys.argv)>1 else 0.004
L = 14.0
x = np.arange(-L, L + dx / 2, dx)


def norm(p):
    p = np.clip(p, 0, None)
    return p / (p.sum() * dx)


def h(p):
    q = p[p > 0]
    return -np.sum(q * np.log(q)) * dx


def conv(p, q):
    return np.convolve(p, q) * dx  # grid of length 2n-1 on [-2L,2L]


def d(p, q):
    # d[P;Q] = h(P - Q') - h(P)/2 - h(Q)/2 ; -Q is the reverse array (grid symmetric)
    return h(conv(p, q[::-1])) - 0.5 * h(p) - 0.5 * h(q)


U = norm(((x >= 0) & (x <= 1)).astype(float))
hU = h(U)


def gauss(s, mu=0.5):
    return norm(np.exp(-0.5 * ((x - mu) / s) ** 2))


print(f"h(U) grid = {hU:.6f} (exact 0)")
g1 = gauss(1.0)
print(f"d[G;G] grid = {d(g1, g1):.6f}  (exact 0.5*log2 = {0.5*np.log(2):.6f})")

# best Gaussian for d[U;G_s]
ss = np.linspace(0.05, 1.5, 59)
vals = [d(U, gauss(s)) for s in ss]
i = int(np.argmin(vals))
s_lo, s_hi = ss[max(i - 1, 0)], ss[min(i + 1, len(ss) - 1)]
for _ in range(30):
    a = s_lo + (s_hi - s_lo) / 3
    b = s_hi - (s_hi - s_lo) / 3
    if d(U, gauss(a)) < d(U, gauss(b)):
        s_hi = b
    else:
        s_lo = a
s_star = 0.5 * (s_lo + s_hi)
G = gauss(s_star)
dUG = d(U, G)
dGG = d(G, G)
print(f"best Gaussian s* = {s_star:.5f}, d[U;G*] = {dUG:.6f}, d[G*;G*] = {dGG:.6f}")
print(f"d[U;U] = {d(U, U):.6f} (exact 0.5)")

# first variation: X = G*(1 + eps*He_k(z)), z=(x-mu)/s*
z = (x - 0.5) / s_star
He3 = z ** 3 - 3 * z
He4 = z ** 4 - 6 * z ** 2 + 3
for eta in [1 / 9, 0.05, 0.01]:
    base = dGG + 2 * eta * dUG
    print(f"\neta={eta:.4f}: tau(G*,G*) = {base:.7f}")
    for name, Hk in [("He4", He4), ("He3", He3)]:
        best = None
        for eps in [-0.08, -0.04, -0.02, -0.01, -0.005, 0.005, 0.01, 0.02, 0.04, 0.08]:
            p = G * (1 + eps * Hk)
            p = norm(p)
            t = d(p, p) + 2 * eta * d(U, p)
            if best is None or t < best[1]:
                best = (eps, t)
        print(f"  dir {name}: best eps={best[0]:+.3f}, tau={best[1]:.7f}, tau - tau(G*) = {best[1]-base:+.3e}")

# --- 一次変分と二次変分（中心差分）。方向 He_k, k=3..6 ---
print("\n# first/second variation at G* (central differences, step e)")
def tau_dir(Hk, eps, eta):
    p = norm(G * (1 + eps * Hk))
    return d(p, p), d(U, p)
for k in range(3, 7):
    Hk = np.polynomial.hermite_e.hermeval(z, [0] * k + [1])
    Hk = Hk / np.sqrt(np.sum(Hk ** 2 * G) * dx)  # L2(G) 正規化
    e = 2e-3
    dp, up = tau_dir(Hk, e, 0)
    dm, um = tau_dir(Hk, -e, 0)
    L_dXX = (dp - dm) / (2 * e)
    L_dUX = (up - um) / (2 * e)
    Q_dXX = (dp + dm - 2 * dGG) / e ** 2
    Q_dUX = (up + um - 2 * dUG) / e ** 2
    print(f"He{k}: dd[X;X]/de={L_dXX:+.2e}  dd[U;X]/de={L_dUX:+.5f}  d2 d[X;X]={Q_dXX:+.5f}  d2 d[U;X]={Q_dUX:+.5f}")
    for eta in [1 / 9, 0.01]:
        Q = Q_dXX + 2 * eta * Q_dUX
        eps = -2 * eta * L_dUX / Q
        pd, pu = tau_dir(Hk, eps, 0)
        t = pd + 2 * eta * pu
        base = dGG + 2 * eta * dUG
        print(f"    eta={eta:.4f}: eps*={eps:+.5f}, tau - tau(G*,G*) = {t-base:+.3e} (pred {-(2*eta*L_dUX)**2/(2*Q):+.3e})")
