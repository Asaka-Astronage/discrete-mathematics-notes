import numpy as np, itertools
def H(w): w = w[w > 0]; return float(-(w*np.log(w)).sum())
def allq(q, p):
    x = np.arange(q); A, B, C, D = [g.ravel() for g in np.meshgrid(x, x, x, x, indexing='ij')]
    W = np.einsum('i,j,k,l->ijkl', p, p, p, p).ravel()
    a, b, c, d = A + B, A - B, C + D, C - D
    V = dict(P=(b + d) % q, Q=(b - d) % q, Z=(a - c) % q, S=(a + c) % q)
    def Hs(s):
        k = np.zeros_like(A)
        for ch in s: k = k*q + V[ch]
        return H(np.bincount(k, weights=W))
    cmi = lambda X, Y, Zc: Hs(X+Zc) + Hs(Y+Zc) - Hs(X+Y+Zc) - (Hs(Zc) if Zc else 0.0)
    J = [cmi('Z', 'Q', 'P'), cmi('Z', 'P', 'Q'), cmi('P', 'Q', 'Z'), cmi('S', 'P', 'Q'), cmi('S', 'Q', 'P'), cmi('S', 'Z', 'P')]
    m = cmi('P', 'Q', ''); return m, sum(J), m - J[2], J
def pred(q, u):
    uh = np.fft.fft(u)/q; w = np.abs(uh)**2; w[0] = 0
    s2 = (w**2).sum(); s3 = (w**3).sum()
    t = sum(w[a]*w[b]*w[(-a-b) % q] for a in range(q) for b in range(q))
    return s2, 6*s2, 4*s3 - 2*t
rng = np.random.default_rng(2026)
cases = []
for q in (3, 5, 7, 9, 11):
    for k in range(2):
        u = rng.standard_normal(q); u -= u.mean(); cases.append((q, 'rand%d' % k, u))
cases.append((9, 'cos(2πx/9)+cos(6πx/9)', np.cos(2*np.pi*np.arange(9)/9) + np.cos(6*np.pi*np.arange(9)/9)))
cases.append((15, 'cos(2πx/15)+cos(10πx/15)', np.cos(2*np.pi*np.arange(15)/15) + np.cos(10*np.pi*np.arange(15)/15)))
print("q | u | 予言 m4, ΣJ4, ι6 | m/ε⁴ (ε=±e1,±e2) | ΣJ/ε⁴ | ι/ε⁶ | max_J/min_J")
for q, nm, u in cases:
    u = u/np.abs(u).max()
    pm, pS, pi6 = pred(q, u); rows = []
    for e in (0.04, -0.04, 0.02, -0.02):
        p = (1 + e*u)/q; m, SJ, io, J = allq(q, p); rows.append((e, m/e**4, SJ/e**4, io/e**6, max(J)/min(J)))
    print(q, nm, "pred: %.6f %.6f %+.6f" % (pm, pS, pi6))
    for r in rows: print("   ε=%+.2f m/ε⁴=%.6f ΣJ/ε⁴=%.6f ι/ε⁶=%+.5f Jmax/Jmin=%.5f" % r)
    sym = lambda i, e: None
    io1 = (rows[0][3] + rows[1][3])/2; io2 = (rows[2][3] + rows[3][3])/2
    print("   対称化 ι/ε⁶: e=0.04 %.5f, e=0.02 %.5f, Richardson %.5f ; 反対称部 (ι(ε)-ι(-ε))/(2ε⁷) e=0.02: %.4f" % (io1, io2, (4*io2 - io1)/3, (rows[2][3] - rows[3][3])/2/0.02))
