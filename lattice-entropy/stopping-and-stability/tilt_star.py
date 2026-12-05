import sys, json, math
from decimal import Decimal as D, getcontext
sig = D(sys.argv[1]); dps = int(sys.argv[2]); getcontext().prec = dps
R = int(float(sig) * math.sqrt(2 * dps * math.log(10))) + 3; xs = list(range(-R, R + 1))
def gauss(s, mu=D(0)):
    w = [(-(D(x) - mu) ** 2 / (2 * s * s)).exp() for x in xs]; t = sum(w); return [v / t for v in w]
def tilt(g, eps):
    w = [v * (1 + eps * (1 if x % 2 == 0 else -1)) for x, v in zip(xs, g)]; t = sum(w); return [v / t for v in w]
def H(p): return -sum(v * v.ln() for v in p if v > 0)
def conv(p, q, sign):
    out = [D(0)] * (4 * R + 1)
    if sign < 0: q = q[::-1]
    for i, u in enumerate(p):
        for j, v in enumerate(q): out[i + j] += u * v
    return out
def pe(p): return sum(v for x, v in zip(xs, p) if x % 2 == 0)
def hb(w0): return -(w0 * w0.ln() + (1 - w0) * (1 - w0).ln())
def delta(p):
    a = pe(p); return H(conv(p, p, 1)) + H(conv(p, p, -1)) - 2 * H(p) - hb(a * a + (1 - a) ** 2)
def psistar(X, eta, mu=D(0)):
    Z = gauss(sig * eta.exp(), mu); a, b = pe(X), pe(Z)
    return H(conv(X, Z, -1)) - H(X) / 2 - H(Z) / 2 - hb(a * b + (1 - a) * (1 - b)) / 2
def argmin(X, mu=D(0)):
    v = D(0)
    for h in [D(10) ** -3, D(10) ** -6, D(10) ** -12, D(10) ** -24]:
        fm, f0, fp = psistar(X, v - h, mu), psistar(X, v, mu), psistar(X, v + h, mu)
        A = (fp + fm - 2 * f0) / (2 * h * h); B = (fp - fm) / (2 * h); v = v - B / (2 * A)
    return v, psistar(X, v, mu)
eps0 = D(repr(json.load(open(f"tilt_hp_sigma{sys.argv[1]}.json"))["eps0"]))
G = gauss(sig); rows = []
v, f = argmin(G); print("G 自身: eta*=%.3e  min Psi*=%.3e  Psi*(G,G)=%.3e" % (v, f, psistar(G, D(0))))
for t in ["-100", "-2", "0.5", "1", "2", "5", "100", "1e6"]:
    eps = eps0 * D(t); X = tilt(G, eps); dl = delta(X); v, f = argmin(X)
    rows.append({"t": t, "eps": float(eps), "delta": float(dl), "eta_star": float(v), "excess_star": float(f), "excess_star_at_G": float(psistar(X, D(0))), "ratio_star": float(f / dl)})
    print(rows[-1])
json.dump({"sigma": sys.argv[1], "rows": rows}, open(f"tilt_star_sigma{sys.argv[1]}.json", "w"), indent=1)
