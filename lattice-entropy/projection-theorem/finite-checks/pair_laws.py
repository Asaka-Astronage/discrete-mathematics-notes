# J は「(b,d) を固定したときの a−c, a+c の条件つき法則」から作る3添字の同時分布で出す（4重和を作らない）。
# m^rob は (P,Q)=(b+d,b−d) の同時表から I(P:Q|f)+H(f|Q) を「定義どおり」に計算する（B1 の式は使わない）。
import math, itertools, numpy as np

def norm(p):
    s = sum(p.values()); return {k: v / s for k, v in p.items() if v > 0}

def ent(w):
    w = np.asarray(w, dtype=float).ravel(); w = w[w > 0]; return float(-(w * np.log(w)).sum())

def law_sum(p1, p2, sgn):
    r = {}
    for x, u in p1.items():
        for y, v in p2.items():
            r[x + sgn * y] = r.get(x + sgn * y, 0.0) + u * v
    return r

def kdist(p1, p2):
    return ent(list(law_sum(p1, p2, -1).values())) - 0.5 * ent(list(p1.values())) - 0.5 * ent(list(p2.values()))

def Js(p1, p2=None):
    """J1..J3, J1',J2' を直接計算。J3' = J2'（X1↔X̃1 の入れ替えで (P,S,Z)→(P,S,−Q)、紙）。"""
    p2 = p2 or p1
    ab = {}
    for x, u in p1.items():
        for y, v in p2.items():
            ab[(x - y, x + y)] = ab.get((x - y, x + y), 0.0) + u * v
    bv = sorted({k[0] for k in ab}); av = sorted({k[1] for k in ab})
    a0 = av[0]; na = av[-1] - a0 + 1; bi = {v: i for i, v in enumerate(bv)}
    M = np.zeros((len(bv), na))
    for (b, a), w in ab.items(): M[bi[b], a - a0] += w
    nb = len(bv)
    # 同時分布 (β,δ,z) と (β,δ,s)
    WZ = np.zeros((nb, nb, 2 * na - 1)); WS = np.zeros((nb, nb, 2 * na - 1))
    for i in range(nb):
        for j in range(nb):
            WZ[i, j] = np.convolve(M[i], M[j][::-1])   # z = a − c, 添字 z + (na−1)
            WS[i, j] = np.convolve(M[i], M[j])         # s = a + c − 2a0
    bb = np.array(bv)
    Pv = (bb[:, None] + bb[None, :]); Qv = (bb[:, None] - bb[None, :])
    def cmi_terms(W):
        # P,Q は (i,j) の関数、第3変数 V は最後の添字
        HPQV = ent(W)
        def group(keys):
            u, inv = np.unique(keys.ravel(), return_inverse=True)
            G = np.zeros((len(u), W.shape[2])); np.add.at(G, inv, W.reshape(-1, W.shape[2])); return G
        GP = group(Pv); GQ = group(Qv)
        HPV = ent(GP); HQV = ent(GQ); HV = ent(W.sum((0, 1)))
        HP = ent(GP.sum(1)); HQ = ent(GQ.sum(1)); HPQ = ent(W.sum(2))
        return HPQV, HPV, HQV, HV, HP, HQ, HPQ
    HPQZ, HPZ, HQZ, HZ, HP, HQ, HPQ = cmi_terms(WZ)
    J1 = HPZ + HPQ - HPQZ - HP           # I(Z:Q|P)
    J2 = HQZ + HPQ - HPQZ - HQ           # I(Z:P|Q)
    J3 = HPZ + HQZ - HPQZ - HZ           # I(P:Q|Z)
    HPQS, HPS, HQS, HS, _, _, _ = cmi_terms(WS)
    J1p = HQS + HPQ - HPQS - HQ          # I(S:P|Q)
    J2p = HPS + HPQ - HPQS - HP          # I(S:Q|P)
    k = kdist(p1, p2); km = kdist(p1, {-x: v for x, v in p2.items()})
    b = {}
    for (bb_, a), w in ab.items(): b[bb_] = b.get(bb_, 0.0) + w
    return dict(J1=J1, J2=J2, J3=J3, J1p=J1p, J2p=J2p, J3p=J2p, SJ=J1 + J2 + J3 + J1p + 2 * J2p, k=k, km=km, b=b)

class PQtab:
    def __init__(self, b):
        bv = sorted(b); Ps = sorted({x + y for x in bv for y in bv}); Qs = sorted({x - y for x in bv for y in bv})
        pi = {v: i for i, v in enumerate(Ps)}; qi = {v: i for i, v in enumerate(Qs)}
        T = np.zeros((len(Ps), len(Qs)))
        for x in bv:
            for y in bv: T[pi[x + y], qi[x - y]] += b[x] * b[y]
        self.T = T; self.Ps = np.array(Ps)
    def F(self, lab):
        """定義どおり：I(P:Q|f) + H(f|Q)、f = lab(P)。"""
        u, inv = np.unique(np.asarray(lab), return_inverse=True)
        C = np.zeros((len(u), self.T.shape[1])); np.add.at(C, inv, self.T)   # (f,Q)
        pf = C.sum(1)
        # I(P:Q|f) = H(P|f) + H(Q|f) − H(P,Q|f) = [H(P) − H(f)] + [H(f,Q) − H(f)] − [H(P,Q) − H(f)]
        HP = ent(self.T.sum(1)); HPQ = ent(self.T); Hf = ent(pf); HfQ = ent(C); HQ = ent(self.T.sum(0))
        I = (HP - Hf) + (HfQ - Hf) - (HPQ - Hf)
        return I + (HfQ - HQ)

def v2c(x, cap):
    x = abs(int(x))
    if x == 0: return cap
    c = 0
    while x % 2 == 0 and c < cap: x //= 2; c += 1
    return c

def set_partitions(n):
    def rec(i, lab, mx):
        if i == n: yield list(lab); return
        for l in range(mx + 2):
            lab.append(l); yield from rec(i + 1, lab, max(mx, l)); lab.pop()
    yield from rec(0, [], -1)
