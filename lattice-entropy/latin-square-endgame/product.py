# 反例の候補：X = (G, B_1, ..., B_r) ∈ Z/p × (Z/p)^r（独立な座標の積）。G は巻いた離散 Gauss（幅 √p/2）、
# B_i は (1-1/p)δ0 + (1/p)δ1。エントロピーは座標ごとに足される。
# P(X) の下界：任意の部分群 H で d[X;U_H] ≥ d[πX; πU_H]（π は第1座標への射影、Ruzsa 距離は準同型で減る）
#   ≥ min_{H'≤Z/p} d[G;U_H'] = min(½H(G), ½(log p − H(G)))。（浮動小数）
import numpy as np
def H(P):
    P = np.asarray(P); P = P[P > 1e-300]; return float(-(P*np.log(P)).sum())
def c1(P, Q): return np.real(np.fft.ifft(np.fft.fft(P)*np.fft.fft(Q))).clip(min=0)
def neg(P): return np.roll(P[::-1], 1)
for p in [31, 101, 211, 401]:
    x = np.arange(p); s = np.sqrt(p)/2
    g = sum(np.exp(-((x-k*p)**2)/(2*s*s)) for k in range(-3, 4)); g /= g.sum()
    b = np.zeros(p); b[0] = 1-1/p; b[1] = 1/p
    def stats(v):
        h = H(v); d = H(c1(v, neg(v))) - h
        S = v.copy()
        for _ in range(p-1): S = c1(S, v)
        return h, d, H(S) - h
    hG, dG, DG = stats(g); hB, dB, DB = stats(b)
    PGlow = 0.5 * min(hG, np.log(p) - hG)
    for r in [0, int(round(dG/dB))]:
        d = dG + r*dB; D = DG + r*DB
        print(f"p={p} r={r}: d={d:.4f} Rbd={D/d:.3f} (Rbd/log p={D/d/np.log(p):.3f}, /(p-1)={D/d/(p-1):.3f})  P>= {PGlow/d:.3f} (P_low/log p={PGlow/d/np.log(p):.3f})")
