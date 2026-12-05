import sys, json, math, numpy as np, scipy.linalg as sl
def kappa(sig, m, Rmul=7.0):
    R = int(Rmul * sig) + 4; xs = np.arange(-R, R + 1); N = len(xs)
    G = np.exp(-(xs - m) ** 2 / (2 * sig * sig)); G /= G.sum(); sg = np.sqrt(G)
    X, Zz = np.meshgrid(xs, xs, indexing="ij"); sw = np.sqrt(np.outer(G, G)).ravel()
    ix, iz = (X - xs[0]).ravel(), (Zz - xs[0]).ravel(); rows = np.arange(N * N)
    Mu = np.zeros((N * N, N)); Mu[rows, ix] = sw / sg[ix]
    Mv = np.zeros((N * N, N)); Mv[rows, iz] = sw / sg[iz]
    A = np.zeros((N * N, 2 * (2 * N - 1))); A[rows, ix + iz] = sw; A[rows, (2 * N - 1) + ix - iz + N - 1] = sw
    Qa = sl.orth(A, rcond=1e-11)
    M = np.hstack([Mu, Mv]); Mp = M - Qa @ (Qa.T @ M); Q = Mp.T @ Mp
    Quu, Quv, Qvv = Q[:N, :N], Q[:N, N:], Q[N:, N:]
    T = Quu + Quv + Quv.T + Qvv                      # Q(u,u)：δ_KB(X,X) の二次形式
    mu1 = (G * xs).sum(); B = np.stack([sg * (xs - mu1), sg * ((xs - mu1) ** 2 - (G * (xs - mu1) ** 2).sum())], 1)
    S0 = Quu                                          # v=0（Z=G そのもの）
    S = Quu - Quv @ B @ np.linalg.pinv(B.T @ Qvv @ B) @ B.T @ Quv.T   # v を接空間で最適化
    P = np.eye(N) - np.outer(sg, sg)
    T, S, S0 = P @ T @ P, P @ S @ P, P @ S0 @ P
    tau, U = np.linalg.eigh(T); keep = tau > 1e-7
    Wh = U[:, keep] / np.sqrt(tau[keep])
    ev, V = np.linalg.eigh(Wh.T @ S @ Wh); ev0 = np.linalg.eigvalsh(Wh.T @ S0 @ Wh)
    umax = Wh @ V[:, -1] / sg                          # 最大方向 u（G に対する相対摂動）
    polys = np.linalg.qr(np.stack([sg * (xs - mu1) ** k for k in range(9)], 1))[0]
    ov = (polys.T @ (sg * umax)); ov = ov ** 2 / (ov ** 2).sum() if (ov ** 2).sum() > 0 else ov
    return {"sigma": sig, "center": m, "R": R, "ker_dim_T(定数を除く)": int((~keep).sum()) - 1, "tau_min_kept": float(tau[keep].min()),
            "kappa_max": float(ev[-1]), "kappa_min": float(ev[0]), "kappa_max_v0": float(ev0[-1]),
            "max方向の多項式次数の重み(0..8)": [round(float(o), 3) for o in ov], "多項式で説明できる割合": float(((polys.T @ (sg * umax)) ** 2).sum() / ((sg * umax) ** 2).sum())}
