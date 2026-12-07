"""Finite abelian difference laws and conditional expectation spectra."""
import numpy as np, itertools
from numpy.linalg import eigvalsh
np.set_printoptions(precision=6, suppress=True)
LOG2 = np.log(2)

def H(p):
    p = np.asarray(p, float).ravel()
    if not np.isfinite(p).all() or p.min() < 0 or abs(p.sum()-1) > 1e-9:
        raise ValueError("entropy requires a probability law")
    p = p[p > 0]
    return float(-(p*np.log(p)).sum())

# ---------- 群の道具 ----------
def f2_sub(n):
    x = np.arange(2**n); return x[:, None] ^ x[None, :]     # x-y = x+y
def cyc_sub(N):
    x = np.arange(N); return (x[:, None] - x[None, :]) % N
def law_diff(sub, a, b):
    out = np.zeros(sub.shape[0]); np.add.at(out, sub, np.outer(a, b)); return out
def dist(sub, a, b):
    return H(law_diff(sub, a, b)) - 0.5*H(a) - 0.5*H(b)

def TstarT_eigs(sub, mu):
    """iid の X1,X2~mu、S=X1-X2。L2(mu) 上の作用素 f -> E[E[f(X1)|S]|X1] の固有値（降順）。"""
    N = len(mu); supp = np.nonzero(mu > 0)[0]
    p = law_diff(sub, mu, mu)
    minus = np.zeros((N, N), int)
    xs, ys = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    minus[xs, sub] = ys                     # minus[x,s] = x - s
    Q = mu[minus]                           # Q[x,s] = P(S=s | X1=x) = mu(x-s)
    with np.errstate(divide='ignore', invalid='ignore'):
        R = np.where(p[:, None] > 0, (mu[None, :]*mu[minus.T])/p[:, None], 0.0)   # R[s,x'] = mu(x')mu(x'-s)/p(s)
    K = Q @ R
    Ks = K[np.ix_(supp, supp)]
    d = np.sqrt(mu[supp])
    A = (d[:, None]*Ks)/d[None, :]
    A = 0.5*(A + A.T)
    return np.sort(eigvalsh(A))[::-1]

def flow_iid(sub,mu0,nu,eta,steps):
    """Damped score iteration with zero-mass atoms omitted from expectations."""
    mu = mu0.copy()
    for _ in range(steps):
        p = law_diff(sub,mu,mu)
        q = law_diff(sub,mu,nu)
        active, reference = mu > 0, nu > 0
        with np.errstate(divide="ignore"):
            potential = (-np.log(p[sub[:,active]]) * mu[active]).sum(1)
            potential += eta*(-np.log(q[sub[:,reference]]) * nu[reference]).sum(1)
        scores = -2*potential/(1+eta)
        if not np.isfinite(scores).any():
            raise ArithmeticError("all score potentials exceed the floating-point range")
        updated = np.exp(scores - scores.max())
        mu = 0.5*(mu + updated/updated.sum())
    assert np.isfinite(mu).all()
    return mu
