from decimal import Decimal as D, getcontext
import sys, json, math
sig = D(sys.argv[1]); prec = int(sys.argv[2]) if len(sys.argv) > 2 else 100
getcontext().prec = prec
R = int(math.ceil(math.sqrt(2 * float(sig) ** 2 * prec * 2.31))) + 3
XS = list(range(-R, R + 1))
def normalize(v):
    t = sum(v); return [a / t for a in v]
def ent(v): return -sum(a * a.ln() for a in v if a > 0)
def conv(p, q, sgn):  # law of P + sgn*Q, both on XS
    out = [D(0)] * (4 * R + 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q):
            k = (i - R) + sgn * (j - R) + 2 * R
            out[k] += a * b
    return out
def gauss(w, m=D(0)):
    return normalize([(-(D(x) - m) ** 2 / (2 * w * w)).exp() for x in XS])
def tilt(eps):
    return normalize([(-(D(x)) ** 2 / (2 * sig * sig)).exp() * (1 + eps * (1 if x % 2 == 0 else -1)) for x in XS])
def HX(p): return ent(p)
def ruzsa(p, q): return ent(conv(p, q, -1)) - ent(p) / 2 - ent(q) / 2
def HW(p):
    e = sum(a for x, a in zip(XS, p) if x % 2 == 0); o = 1 - e
    q0 = e * e + o * o; q1 = 1 - q0
    return -(q0 * q0.ln() + q1 * q1.ln())
def dkb(p, q):
    e1 = sum(a for x, a in zip(XS, p) if x % 2 == 0); e2 = sum(a for x, a in zip(XS, q) if x % 2 == 0)
    q0 = e1 * e2 + (1 - e1) * (1 - e2); q1 = 1 - q0
    hw = -(q0 * q0.ln() + q1 * q1.ln())
    return ent(conv(p, q, 1)) + ent(conv(p, q, -1)) - ent(p) - ent(q) - hw
def newton_w(p, w0, m=D(0), iters=12):
    h = D(10) ** (-(prec // 5))
    f = lambda w: ruzsa(p, gauss(w, m))
    w = w0
    for _ in range(iters):
        fp, f0, fm = f(w + h), f(w), f(w - h)
        g1 = (fp - fm) / (2 * h); g2 = (fp - 2 * f0 + fm) / (h * h)
        step = g1 / g2
        w = w - step
        if abs(step) < D(10) ** (-(prec // 2) + 5): break
    return f(w), w
G = tilt(D(0))
pe = sum(a for x, a in zip(XS, G) if x % 2 == 0); po = 1 - pe
th0 = sum((-(D(n)) ** 2 / (sig * sig)).exp() for n in range(-2 * R, 2 * R))
th1 = sum((-(D(n) + D("0.5")) ** 2 / (sig * sig)).exp() for n in range(-2 * R, 2 * R))
c_formula = 2 * pe * po * (pe - po) * (th0 / th1).ln()
hwG = HW(G)
dGG = ruzsa(G, G)
mG, wG = newton_w(G, sig)
s = hwG / 2 - mG
out = {"sigma": str(sig), "prec": prec, "R": R, "dGG_minus_halfHW": float(dGG - hwG / 2), "s": float(s), "w_star_minus_sigma": float(wG - sig)}
he = D(10) ** (-(prec // 3))
fA = lambda e: ruzsa(tilt(e), G) - HW(tilt(e)) / 2
cA_fd = (fA(he) - fA(-he)) / (2 * he)
out["c_formula"] = float(c_formula); out["c_lemmaA_fd"] = float(cA_fd); out["c_rel_diff"] = float(abs(cA_fd - c_formula) / c_formula)
dw = he
ke = (sum(a for x, a in zip(XS, gauss(sig + dw)) if x % 2 == 0) - sum(a for x, a in zip(XS, gauss(sig - dw)) if x % 2 == 0)) / (2 * dw)
dB_fd = (ruzsa(G, gauss(sig + dw)) - ruzsa(G, gauss(sig - dw))) / (2 * dw)
out["lemmaB_fd"] = float(dB_fd); out["lemmaB_formula"] = float(-(pe - po) * (th0 / th1).ln() * ke)
pi = math.pi; sf = float(sig)
out["asym_c_4"] = 4 * math.exp(-1.5 * pi ** 2 * sf ** 2); out["asym_c_8_report"] = 8 * math.exp(-1.5 * pi ** 2 * sf ** 2)
out["asym_s"] = 64 * pi ** 4 * sf ** 4 * math.exp(-4 * pi ** 2 * sf ** 2)
out["log2_minus_HW_G"] = float(D(2).ln() - hwG); out["asym_8e"] = 8 * math.exp(-2 * pi ** 2 * sf ** 2); out["asym_32e_report"] = 32 * math.exp(-2 * pi ** 2 * sf ** 2)
res = []
for k in (D(1), D(2), D(3)):
    eps = k * s / c_formula
    X = tilt(eps)
    mX, wX = newton_w(X, wG)
    phi = mX - HW(X) / 2
    dl = dkb(X, X)
    row = {"eps_over_s_c": float(k), "eps": float(eps), "phi_m0": float(phi), "delta": float(dl), "ratio_m0": float(phi / dl)}
    if k == 2:
        scan = {}
        for m in ("0.01", "0.05", "0.25", "0.5"):
            mm, ww = newton_w(X, wG, m=D(m))
            scan[m] = float(mm - HW(X) / 2)
        row["center_scan_excess"] = scan
        row["point_mass_excess"] = float(HX(X) / 2 - HW(X) / 2)
        Z = gauss(wX)
        e1 = sum(a for x, a in zip(XS, X) if x % 2 == 0); e2 = sum(a for x, a in zip(XS, Z) if x % 2 == 0)
        q0 = e1 * e2 + (1 - e1) * (1 - e2); hxz = -(q0 * q0.ln() + (1 - q0) * (1 - q0).ln())
        row["lemmaC_check"] = float(ruzsa(X, Z) - hxz / 2 - dkb(X, Z) / 2)
    res.append(row)
out["rows"] = res
print(json.dumps(out, indent=1))
