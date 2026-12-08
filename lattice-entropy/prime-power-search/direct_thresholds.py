"""Independent real-space differences and subgroup quotients in dimensions one through three."""
import itertools
from functools import cache
import gzip
import json
import math
from pathlib import Path
import numpy as np

def H(p): p = np.asarray(p, float).ravel(); p = p[p > 1e-300]; return float(-(p * np.log(p)).sum())
def diff(A, B, p, n):
    Br = np.flip(B, axis=tuple(range(n))); Br = np.roll(Br, 1, axis=tuple(range(n)))  # Br[y] = B[-y]
    out = np.zeros_like(A)
    for x in zip(*np.nonzero(A > 1e-300)):
        out += A[x] * np.roll(Br, shift=x, axis=tuple(range(n)))
    return out
def d(a, b, p, n): return H(diff(a, b, p, n)) - 0.5 * H(a) - 0.5 * H(b)
def normvecs(p, n):
    for v in itertools.product(range(p), repeat=n):
        nz = [c for c in v if c]
        if nz and nz[0] == 1: yield np.array(v)
@cache
def subspaces(p, n):
    """{0}, 直線, (n=3 なら平面＝直線の直交補), 全体。各部分空間を「点→剰余類の番号」で返す。"""
    pts = np.array(list(itertools.product(range(p), repeat=n)))
    out = [("zero", np.arange(len(pts)), 1), ("all", np.zeros(len(pts), int), p ** n)]
    for v in normvecs(p, n):  # 直線 <v>：剰余類は x mod <v>。射影の代わりに直交補の座標で番号付け
        # 直線の剰余類の番号：x を <v> で割る＝ v に独立な n−1 個の汎関数の値
        fs = [w for w in normvecs(p, n) if int(np.dot(w, v)) % p == 0]
        # n−1 個の独立な汎関数を選ぶ
        basis = []
        for w in fs:
            M = np.array(basis + [w]) if basis else np.array([w])
            if np.linalg.matrix_rank(M) > len(basis) and rank_p(M, p) == len(basis) + 1: basis.append(w)
            if len(basis) == n - 1: break
        lab = np.zeros(len(pts), int)
        for w in basis: lab = lab * p + (pts @ w) % p
        out.append(("line", lab, p))
        if n == 3:  # 平面 v^⊥：剰余類の番号は <v,x>
            out.append(("plane", (pts @ v) % p, p * p))
    return out
def rank_p(M, p):
    M = [list(map(int, r)) for r in M]; r = 0; cols = len(M[0])
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]; inv = pow(M[r][c], p - 2, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p: f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r
def dU(nu, lab, size):  # d[ν;U_H] = H(ν mod H) + log|H| − ½H(ν) − ½log|H|
    q = np.bincount(lab, weights=nu.ravel()); return H(q) + 0.5 * math.log(size) - 0.5 * H(nu)
def check(i):
    r = rows[i]; g = i.split(":")[0]
    if g.startswith("Z/"): p, n = int(g[2:]), 1
    else: p, n = int(g[1:].split("^")[0]), int(g.split("^")[1])
    ds = [np.array(x, float).reshape((p,) * n) for x in [laws[j] for j in r["laws"]]]; ds = [x / x.sum() for x in ds]
    n1, n2, x1, x2 = ds
    k = d(x1, x2, p, n); D = d(n1, x1, p, n) + d(n2, x2, p, n)
    subs = subspaces(p, n) if n > 1 else [("zero", np.arange(p), 1), ("all", np.zeros(p, int), p)]
    As = [(dU(n1, lab, s) + dU(n2, lab, s), kind) for kind, lab, s in subs]
    A, kind = min(As)
    t = k / (A - D)
    for name,value in (("eta_thr", t), ("k", k), ("D", D), ("A", A)):
        if not math.isclose(value, r[name], abs_tol=1e-8, rel_tol=1e-8):
            raise ValueError((i, name, value, r[name]))
    return {"id": i, "eta_thr": t, "k": k, "D": D, "A": A}

if __name__ == "__main__":
    with gzip.open(Path(__file__).with_name("thresholds.json.gz"), "rt") as f:
        data = json.load(f)
    rows = {r["id"]: r for r in data["rows"]}
    laws = data["laws"]
    selected = [name for name in rows if name.endswith((":U:best", ":line:best", ":nonproduct:best"))]
    selected.extend(name for name in rows if ":supplement:" in name)
    selected.append("F7^3:g2b:best")
    for name in selected:
        print(name, check(name)["eta_thr"], flush=True)
