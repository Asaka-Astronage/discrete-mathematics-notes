"""Compare stored laws with products of their marginals in every direct decomposition."""
import gzip
import json
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "odd-order-search"))
from fp import Grp

def tv_from_product(G, a):
    """a が F_p の何かの基底で積（n=2：直線⊕直線、n=3：直線⊕平面）になっているか。min over 分解 の全変動距離。積なら 0。平行移動には不変。"""
    p = G.shape[0]; n = G.r; a = np.asarray(a, float); best = 9.0
    lines = [i for i in range(G.nsub) if G.orders[i] == p]; comp = [i for i in range(G.nsub) if G.orders[i] == p ** (n - 1)]
    if n == 1: return 0.0
    P = {i: np.bincount(G.labels[i], weights=a, minlength=G.nq[i]) for i in set(lines) | set(comp)}   # G/H の上の周辺
    for i in lines:
        for j in comp:
            if n == 2 and j <= i: continue
            if (G.labels[i] == 0)[G.labels[j] == 0].sum() > 1: continue        # 直線が平面に含まれる（直和でない）
            best = min(best, 0.5 * np.abs(a - P[i][G.labels[i]] * P[j][G.labels[j]]).sum())  # G ≅ G/H_i × G/H_j
    return best
def line_mass(G, a):
    """a の質量が一つの直線の剰余類にどれだけ載るか（最大）。"""
    p = G.shape[0]; a = np.asarray(a, float); return max(np.bincount(G.labels[i], weights=a, minlength=G.nq[i]).max() for i in range(G.nsub) if G.orders[i] == p) if G.r > 1 else 1.0

if __name__ == "__main__":
    with gzip.open(Path(__file__).with_name("thresholds.json.gz"), "rt") as stream:
        data = json.load(stream)
    for row in data["rows"]:
        if not row["id"].endswith(":nonproduct:best"):
            continue
        field, n = row["id"].split(":")[0][1:].split("^")
        group = Grp((int(field),)*int(n))
        laws = [np.asarray(data["laws"][i]) for i in row["laws"]]
        distances = [tv_from_product(group, law) for law in laws]
        np.testing.assert_allclose(distances, row["tv_from_product"], atol=1e-8)
        print(row["id"], min(distances), max(distances))
