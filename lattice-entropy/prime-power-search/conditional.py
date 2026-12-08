"""Conditional entropy and joint laws on the q by q array in Section 4.1."""
import numpy as np
from ent import H, dil, convA, ratios

def dist(g, a, b):
    return H(convA(g, a, dil(g, b, -1))) - 0.5 * H(a) - 0.5 * H(b)

def Dmulti(g, Xs):
    return H(convA(g, *Xs)) - np.mean([H(x) for x in Xs])

def joint3(g, q, Xs, coefX, coefY):
    """(A, Y, S) の同時分布。A の X_ij の係数 2i、Y の係数 coefY(i,j)、S は 1。G^3 上の配列 (N,N,N)。"""
    N = g.N; Fs = [np.fft.fftn(np.asarray(x).reshape(g.shape)).ravel() for x in Xs]
    el = g.el
    tot = np.ones((N, N, N), dtype=complex)
    for i in range(q):
        for j in range(q):
            ca = coefX(i, j); cy = coefY(i, j)
            f = g.idx(ca * el[:, None, None, :] + cy * el[None, :, None, :] + el[None, None, :, :])
            tot *= Fs[j][f]
    P = np.real(np.fft.ifftn(tot.reshape(g.shape * 3))).reshape(N, N, N)
    P = np.clip(P, 0, None); return P / P.sum()

def Hm(P): return H(P.ravel())

def endgame(g, q, Xs, X0, eta, Lam):
    N = g.N
    k = Dmulti(g, Xs); U = convA(g, *Xs); HU = H(U)
    Rq = ratios(g, U, q)
    A = convA(g, *[dil(g, U, (2 * r) % q) for r in range(q)])
    HA = H(A)
    PAC = joint3(g, q, Xs, lambda i, j: 2 * i, lambda i, j: -(i + j))   # (A, C, S)
    PAB = joint3(g, q, Xs, lambda i, j: 2 * i, lambda i, j: -(i - j))   # (A, B, S)
    # 周辺
    PA = PAC.sum((1, 2)); PS = PAC.sum((0, 1)); PAS = PAC.sum(1); PCS = PAC.sum(0); PBS = PAB.sum(0)
    chk_A = abs(PA - A).max()
    I_AC_S = Hm(PAS) + Hm(PCS) - Hm(PAC) - Hm(PS)
    I_AB_S = Hm(PAS) + Hm(PBS) - Hm(PAB) - Hm(PS)
    I_A_S = H(PA) + H(PS) - Hm(PAS)
    # A* = A | (C, S)
    sig = 0.0; Dq = 0.0; dcond = 0.0
    for c in range(N):
        for s in range(N):
            w = PAC[:, c, s].sum()
            if w < 1e-14: continue
            a = PAC[:, c, s] / w
            Q = ratios(g, a, q)
            sig += w * Q["sigma"]; Dq += w * Q["Dq"]; dcond += w * dist(g, a, X0)
    dA = dist(g, A, X0); dU = dist(g, U, X0); dX = [dist(g, x, X0) for x in Xs]
    termi = q * (dcond - dA); termii = q * (dA - dU); termiii = sum(dU - x for x in dX)
    out = dict(k=k, eta=eta, q=q, tau=Dmulti(g, Xs) + eta * sum(dX),
               HU=HU, DUq=Rq["Dq"], dUU=Rq["dUU"], sigmaU=Rq["sigma"], lin=Rq["lin"], Rc_U=Rq["Rc"], Rcomb_U=Rq["Rcomb"], Rb_U=Rq["Rb"],
               HA_minus_HU=HA - HU, I_AB_S=I_AB_S, I_AC_S=I_AC_S, I_A_S=I_A_S, sigma_Astar=sig, D_Astar_q=Dq, chk_A=chk_A,
               H_A_S=Hm(PAS) - Hm(PS), H_B_S=Hm(PBS) - Hm(PS), H_C_S=Hm(PCS) - Hm(PS),
               term_i=termi, term_ii=termii, term_iii=termiii)
    # 不等式ごとの「実測／上界」
    r = {}
    r["(28)D[U^q]/(1+eta q/2)k"] = Rq["Dq"] / ((1 + eta * q / 2) * k) if k > 1e-12 else None
    r["(44)I[A:B|S]/(eta q k)"] = I_AB_S / (eta * q * k) if k > 1e-12 else None
    r["L6 sigma[A*]/(3 I[A:B|S])"] = sig / (3 * I_AB_S) if I_AB_S > 1e-12 else None
    r["(P2) D[A*^q]/((q-1)sigma[A*])"] = Dq / ((q - 1) * sig) if sig > 1e-12 else None
    r["(P2) D[A*^q]/sigma[A*]"] = Dq / sig if sig > 1e-12 else None
    r["(46) D[A*^q]/(3q(q-1)eta k)"] = Dq / (3 * q * (q - 1) * eta * k) if k > 1e-12 else None
    r["L5 (H[A]-H[U])/(Lam d[U;U])"] = (HA - HU) / (Lam * Rq["dUU"]) if Rq["dUU"] > 1e-12 else None
    r["(H[A]-H[U])/d[U;U]"] = (HA - HU) / Rq["dUU"] if Rq["dUU"] > 1e-12 else None
    r["(H[A]-H[U])/D[U^q]"] = (HA - HU) / Rq["Dq"] if Rq["Dq"] > 1e-12 else None
    r["(33) d[U;U]/(q/(q-1) D[U^q])"] = Rq["dUU"] / (q / (q - 1) * Rq["Dq"]) if Rq["Dq"] > 1e-12 else None
    r["(iii)/(q k/2)"] = termiii / (q * k / 2) if k > 1e-12 else None
    r["(ii)/((q/2)(H[A]-H[U]))"] = termii / (q / 2 * (HA - HU)) if HA - HU > 1e-12 else None
    r["(i)/((q/2)(I[A:S]+I[A:C|S]))"] = termi / (q / 2 * (I_A_S + I_AC_S)) if I_A_S + I_AC_S > 1e-12 else None
    out["ratios"] = r
    return out

LAM = {3: 1, 5: 5, 7: 9, 9: 15, 11: 17, 13: 21}
