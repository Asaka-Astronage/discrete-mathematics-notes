# 二分法「Rbd(X) = D[X^q]/d[X;X] が大きい ⇒ X は剰余類に O(1)·d で近い」を F_p^2 の積の分布で試す（浮動小数）。
# X = (G, B)：G は Z/p の巻いた離散 Gauss（幅 s）、B は (1-e)δ0 + eδ1。部分群は {0}、p+1 本の直線、全体。
import numpy as np, sys
def H(P):
    P = P[P > 1e-300]; return float(-(P*np.log(P)).sum())
def conv(P, Q): return np.real(np.fft.ifft2(np.fft.fft2(P)*np.fft.fft2(Q))).clip(min=0)
def neg(P): return np.roll(np.flip(P, (0, 1)), 1, (0, 1))
def run(p, s, e):
    x = np.arange(p); g = sum(np.exp(-((x - k*p)**2)/(2*s*s)) for k in range(-3, 4)); g /= g.sum()
    b = np.zeros(p); b[0] = 1-e; b[1] = e
    X = np.outer(g, b)
    HX = H(X); dXX = H(conv(X, neg(X))) - HX
    S = X.copy()
    for _ in range(p-1): S = conv(S, X)
    D = H(S) - HX
    # 部分群
    subs = {"0": [(0, 0)], "all": [(i, j) for i in range(p) for j in range(p)]}
    for a in range(p):   # 直線 {t(1,a)} と {t(0,1)}
        subs[f"(1,{a})"] = [(t % p, (t*a) % p) for t in range(p)]
    subs["(0,1)"] = [(0, t) for t in range(p)]
    best = None
    for name, pts in subs.items():
        U = np.zeros((p, p))
        for (i, j) in pts: U[i, j] = 1.0/len(pts)
        dXU = H(conv(X, neg(U))) - 0.5*HX - 0.5*np.log(len(pts))
        if best is None or dXU < best[1]: best = (name, dXU)
    return dict(p=p, s=s, e=e, d=dXX, D=D, Rbd=D/dXX, P=best[1]/dXX, H=best[0], logp=np.log(p))
for p in [31, 61, 101]:
    for s in [np.sqrt(p)/2, np.sqrt(p)]:
        for e in [0.05, 0.1, 0.2]:
            r = run(p, s, e)
            print(" ".join(f"{k}={v:.4f}" if isinstance(v, float) else f"{k}={v}" for k, v in r.items()), f"Rbd/(q-1)={r['Rbd']/(p-1):.3f} P/logp={r['P']/r['logp']:.3f}")
    # 比較：Gauss 単体（B=点質量）
    r = run(p, np.sqrt(p)/2, 0.0)
    print("Gauss only:", f"Rbd={r['Rbd']:.3f} P={r['P']:.3f} Rbd/logp={r['Rbd']/r['logp']:.3f} P/logp={r['P']/r['logp']:.3f}")
