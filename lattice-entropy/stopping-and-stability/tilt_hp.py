import sys, json, math
from decimal import Decimal as D, getcontext
sig = D(sys.argv[1]); dps = int(sys.argv[2]) if len(sys.argv) > 2 else 160
getcontext().prec = dps
R = int(float(sig) * math.sqrt(2 * dps * math.log(10))) + 3
xs = list(range(-R, R + 1))
def gauss(s, mu=D(0)):
    w = [(-(D(x) - mu) ** 2 / (2 * s * s)).exp() for x in xs]; t = sum(w); return [v / t for v in w]
def tilt(g, eps):
    w = [v * (1 + eps * (1 if x % 2 == 0 else -1)) for x, v in zip(xs, g)]; t = sum(w); return [v / t for v in w]
def H(p):
    return -sum(v * v.ln() for v in p if v > 0)
def conv(p, q, sign):
    n = len(p); out = [D(0)] * (4 * R + 1)
    if sign < 0: q = q[::-1]     # X − Z：q を反転（台は対称な範囲）
    for i, u in enumerate(p):
        if u == 0: continue
        for j, v in enumerate(q):
            out[i + j] += u * v
    return out
def HW(p):
    pe = sum(v for x, v in zip(xs, p) if x % 2 == 0); po = 1 - pe
    w0 = pe * pe + po * po; w1 = 1 - w0
    return -(w0 * w0.ln() + w1 * w1.ln()), pe
def delta(p):
    return H(conv(p, p, 1)) + H(conv(p, p, -1)) - 2 * H(p) - HW(p)[0]
class Ctx:
    def __init__(s, X):
        s.X = X; s.HX = H(X); s.hw = HW(X)[0]
    def psi(s, eta, mu=D(0)):
        Z = gauss(sig * eta.exp(), mu)
        return H(conv(s.X, Z, -1)) - s.HX / 2 - H(Z) / 2 - s.hw / 2
def argmin_eta(c):
    """放物線の当てはめを刻みを縮めながら繰り返す（Psi は eta で滑らか）。"""
    v = D(0)
    for h in [D(10) ** -3, D(10) ** -6, D(10) ** -12, D(10) ** -24, D(10) ** -40]:
        fm, f0, fp = c.psi(v - h), c.psi(v), c.psi(v + h)
        A = (fp + fm - 2 * f0) / (2 * h * h); B = (fp - fm) / (2 * h)
        v = v - B / (2 * A)
    return v, c.psi(v), A
G = gauss(sig)
out = {"sigma": str(sig), "dps": dps, "R": R}
cG = Ctx(G)
out["H_G"] = float(cG.HX); out["halfHW_G"] = float(cG.hw / 2)
out["log2_minus_HW_G"] = float(D(2).ln() - cG.hw)
out["delta_G"] = float(delta(G)); out["Psi_G_G"] = float(cG.psi(D(0)))
eta0, psi0, A0 = argmin_eta(cG)
s = -psi0
out["eta_star_G"] = float(eta0); out["slack_s"] = float(s); out["curv_eta"] = float(A0)
pe = HW(G)[1]; po = 1 - pe
G2 = gauss(sig / D(2).sqrt())          # ∝ exp(−2α x^2)·…：θ0, θ1 は exp(−2α x^2) の整数・半整数の和
th0 = sum((-(D(x)) ** 2 / (sig * sig)).exp() for x in xs)
th1 = sum((-(D(x) + D(1) / 2) ** 2 / (sig * sig)).exp() for x in xs)
c_formula = (pe - po) * (th0 / th1).ln() * (2 * pe * po)
e = D(10) ** -60
c_num = (Ctx(tilt(G, e)).psi(D(0)) - Ctx(tilt(G, -e)).psi(D(0))) / (2 * e)
out["c_formula"] = float(c_formula); out["c_num"] = float(c_num); out["pe_minus_po"] = float(pe - po)
eps0 = s / c_num
out["eps0"] = float(eps0); rows = []
for t in ["0.5", "1", "1.5", "2", "3", "5", "10", "30", "100"]:
    eps = eps0 * D(t); X = tilt(G, eps); c = Ctx(X)
    dl = delta(X); eta, psi, A = argmin_eta(c)
    hm = D(10) ** -20
    cur_mu = (c.psi(eta, hm) + c.psi(eta, -hm) - 2 * psi) / (hm * hm)
    rows.append({"t": t, "eps": float(eps), "delta": float(dl), "delta_over_eps2": float(dl / eps / eps), "eta_star": float(eta),
                 "excess_min_over_gauss": float(psi), "excess_at_Z_G": float(c.psi(D(0))), "ratio": float(psi / dl),
                 "curv_eta": float(A), "curv_mu": float(cur_mu), "H_X": float(c.HX), "half_H_W": float(c.hw / 2)})
out["rows"] = rows
if len(sys.argv) > 3:
    X = tilt(G, eps0 * 2); c = Ctx(X); base = argmin_eta(c)[1]; sc = []
    def argmin_eta_mu(c, mu):
        v = D(0)
        for h in [D(10) ** -3, D(10) ** -6, D(10) ** -12, D(10) ** -24]:
            fm, f0, fp = c.psi(v - h, mu), c.psi(v, mu), c.psi(v + h, mu)
            A = (fp + fm - 2 * f0) / (2 * h * h); B = (fp - fm) / (2 * h); v = v - B / (2 * A)
        return v, c.psi(v, mu)
    for mu in ["0.01", "0.05", "0.1", "0.2", "0.3", "0.4", "0.5"]:
        v, f = argmin_eta_mu(c, D(mu)); sc.append({"mu": mu, "eta": float(v), "excess": float(f), "excess_minus_mu0": float(f - base), "rel": float((f - base) / base)})
    for eta in ["-1", "-0.3", "-0.1", "-0.01", "0.01", "0.1", "0.3", "1"]:
        sc.append({"mu": "0", "eta_fixed": eta, "excess": float(c.psi(D(eta)))})
    out["scan_t2"] = sc; out["excess_t2"] = float(base)
    print(json.dumps(sc, indent=0))
json.dump(out, open(f"tilt_hp_sigma{sys.argv[1]}.json", "w"), indent=1)
