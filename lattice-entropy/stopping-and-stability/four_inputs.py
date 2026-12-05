import numpy as np, math
def _H(w):
    w = w[w > 1e-300]; return float(-(w * np.log(w)).sum())
def quant(x1, p1, x2, p2, mod=None):
    x1 = np.asarray(x1, dtype=np.int64); x2 = np.asarray(x2, dtype=np.int64)
    p1 = np.asarray(p1, float); p2 = np.asarray(p2, float); p1 = p1 / p1.sum(); p2 = p2 / p2.sum()
    A = x1[:, None, None, None]; B = x2[None, :, None, None]; C = x1[None, None, :, None]; D = x2[None, None, None, :]
    W = (p1[:, None, None, None] * p2[None, :, None, None] * p1[None, None, :, None] * p2[None, None, None, :]).ravel()
    a, b, c, d = A + B, A - B, C + D, C - D
    V = dict(S=(a + c), P=(b + d), Q=(b - d), Z=(a - c))
    sh = W.shape[0]
    for key in V:
        v = np.broadcast_to(V[key], (len(x1), len(x2), len(x1), len(x2))).ravel()
        v = v % mod if mod else v - v.min()
        V[key] = v
    Bz = int(max(v.max() for v in V.values())) + 1
    cache = {}
    def Hs(names):
        names = ''.join(sorted(names))
        if names not in cache:
            keyv = np.zeros(sh, dtype=np.int64)
            for ch in names: keyv = keyv * Bz + V[ch]
            if Bz ** len(names) > 6e7:
                _, inv = np.unique(keyv, return_inverse=True); keyv = inv.ravel()
            cache[names] = _H(np.bincount(keyv, weights=W))
        return cache[names]
    def cmi(x, y, z): return Hs(x + z) + Hs(y + z) - Hs(z) - Hs(x + y + z)
    r = dict(J1=cmi('Z', 'Q', 'P'), J2=cmi('Z', 'P', 'Q'), J3=cmi('P', 'Q', 'Z'),
             J1p=cmi('S', 'P', 'Q'), J2p=cmi('S', 'Q', 'P'), J3p=cmi('S', 'Z', 'P'))
    r['SigmaJ'] = sum(r.values())
    if mod and mod % 2 == 1:
        Hpi = 0.0
    elif mod:
        Hpi = _H(np.bincount(V['P'] % 2, weights=W))
    else:
        par = (np.broadcast_to(b + d, (len(x1), len(x2), len(x1), len(x2))).ravel()) % 2
        Hpi = _H(np.bincount(par, weights=W))
    r['m_pi'] = Hs('P') + Hs('Q') - Hs('PQ') - Hpi
    r['iota'] = r['m_pi'] - r['J3']
    r['x_pi'] = Hs('P') + Hs('Z') - Hs('PZ') - Hpi   # I(P;Z|π)
    r['y_pi'] = Hs('Q') + Hs('Z') - Hs('QZ') - Hpi   # I(Q;Z|π)
    w2 = (p1[:, None] * p2[None, :]).ravel(); aa = (x1[:, None] + x2[None, :]).ravel(); bb = (x1[:, None] - x2[None, :]).ravel()
    if mod: aa = aa % mod; bb = bb % mod
    Ha = _H(np.bincount(aa - aa.min(), weights=w2)); Hb = _H(np.bincount(bb - bb.min(), weights=w2))
    H1, H2 = _H(p1), _H(p2)
    r['k'] = Hb - 0.5 * H1 - 0.5 * H2
    Hpar = 0.0 if (mod and mod % 2 == 1) else _H(np.bincount(aa % 2, weights=w2))
    r['dKB_XX'] = Ha + Hb - H1 - H2 - Hpar
    r['H1'] = H1; r['H2'] = H2
    r['e2_slack'] = (1 / 9) * 0.5 * (H1 + H2) - r['k']
    return r
def dgauss(sigma, R, center=0.0):
    c = int(round(center)); x = np.arange(c - R, c + R + 1); g = np.exp(-(x - center) ** 2 / (2 * sigma ** 2)); return x, g / g.sum()
def herm(n, t):
    h0, h1 = np.ones_like(t, dtype=float), t.astype(float)
    if n == 0: return h0
    for j in range(1, n): h0, h1 = h1, t * h1 - j * h0
    return h1 / math.sqrt(math.factorial(n))
def normalize(u, g, mode="L2(G)=1"):
    u = u - (g * u).sum()
    if mode == "L2(G)=1": u = u / math.sqrt((g * u * u).sum())
    return u
