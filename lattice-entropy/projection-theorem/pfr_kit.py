"""PFR（整数の Marton 予想）の共通の検査器。Z^d 上の有限台の確率変数を dict{tuple: 確率} で表す。
エントロピーは自然対数（nats）。厳密さ：浮動小数（区分は「数値」）。有理数の厳密計算が要るときは fractions 版を別に書くこと。
使い方: import pfr_kit as pk
"""
import math, itertools
from collections import defaultdict
LOG2 = math.log(2)

def norm(p):
    s = sum(p.values()); return {k: v / s for k, v in p.items() if v > 0}
def H(p):
    return -sum(v * math.log(v) for v in p.values() if v > 0)
def conv(p, q, sign=1):
    """X+Y（sign=1）か X−Y（sign=−1）の分布。X, Y は独立。"""
    r = defaultdict(float)
    for a, u in p.items():
        for b, v in q.items():
            r[tuple(x + sign * y for x, y in zip(a, b))] += u * v
    return dict(r)
def doubling(p):            # Δ = H(X+X′) − H(X)
    return H(conv(p, p)) - H(p)
def ruzsa(p, q):            # d[X;Y] = H(X−Y′) − H(X)/2 − H(Y)/2
    return H(conv(p, q, -1)) - H(p) / 2 - H(q) / 2
def kb_defect(p, q):
    """恒等式 (★)：d[X;Y]+d[X;−Y] = H(W) + δ_KB、W = (X+Y) mod 2。δ_KB と H(W) を返す（2ねじれ無しの Z^d）。"""
    joint = defaultdict(float)
    for a, u in p.items():
        for b, v in q.items():
            s = tuple(x + y for x, y in zip(a, b)); t = tuple(x - y for x, y in zip(a, b))
            joint[(s, t)] += u * v
    S = defaultdict(float); T = defaultdict(float); W = defaultdict(float); SW = defaultdict(float); TW = defaultdict(float)
    for (s, t), w in joint.items():
        par = tuple(x % 2 for x in s); S[s] += w; T[t] += w; W[par] += w; SW[(s, par)] += w; TW[(t, par)] += w
    I_cond = H(SW) + H(TW) - H(joint) - H(W)   # I(S:T|W) = H(S,W)+H(T,W)−H(S,T,W)−H(W)、W は S の関数
    return I_cond, H(W)
def wang_error_bits(M):
    """Wang（arXiv:2609.21459 定理1.1）の誤差（ビット）。M = max エントロピー（ビット）。M ≤ 1 では 1/2 で打ち切る。"""
    if M <= 1: return 0.5
    return min(0.5, 3 * math.log2(math.e) / (4 * (M - 1)) + 0.75 * math.log2(1 + 2 ** (-(M - 1) / 2)))

# ---- 例（難例・関門の世界） ----
def binom1(n):
    return {(k,): math.comb(n, k) / 2 ** n for k in range(n + 1)}
def product(*ps):
    out = {(): 1.0}
    for p in ps:
        out = {a + b: u * v for a, u in out.items() for b, v in p.items()}
    return out
def disc_gauss(d, sigma, rho=0.0, R=None):
    """Z^d の離散 Gauss。d=2 のときは相関 rho。台は |x_i| ≤ R。"""
    R = R or int(6 * sigma) + 1; p = {}
    for x in itertools.product(range(-R, R + 1), repeat=d):
        if d == 2:
            q = (x[0] ** 2 - 2 * rho * x[0] * x[1] + x[1] ** 2) / (2 * sigma ** 2 * (1 - rho ** 2))
        else:
            q = sum(t * t for t in x) / (2 * sigma ** 2)
        p[x] = math.exp(-q)
    return norm(p)
def bernoulli_counterexample(d, p_, n=40):
    """薄い座標を含む例：(Bernoulli(p) を d−1 個, 二項 B(n))。"""
    return product(*[{(0,): 1 - p_, (1,): p_}] * (d - 1), binom1(n))
def line_plus_point(n=60, eps=0.01):
    p = {(k, 0): (1 - eps) * math.comb(n, k) / 2 ** n for k in range(n + 1)}; p[(n // 2, 2)] = eps; return p
def beatty(n=200, alpha=math.sqrt(2)):
    b = binom1(n); return {(k, math.floor(k * alpha)): v for (k,), v in b.items()}
def uniform_box(*sides):
    return norm({x: 1.0 for x in itertools.product(*[range(s) for s in sides])})

def hard_instances():
    """（名前, 分布, 次元 d）。倍化の下界 (d/2)log2 の検査用。"""
    yield "積の二項 B40×B40", product(binom1(40), binom1(40)), 2
    yield "離散Gauss σ=4 相関0.9", disc_gauss(2, 4.0, 0.9), 2
    yield "Bernoulli(0.01)×B40（薄い座標）", bernoulli_counterexample(2, 0.01), 2
    yield "直線＋外に1%", line_plus_point(), 2
    yield "Beatty (k,⌊k√2⌋)", beatty(200), 2
    yield "一様 20×20", uniform_box(20, 20), 2

if __name__ == "__main__":
    for name, p, d in hard_instances():
        I, HW = kb_defect(p, p)
        print(f"{name:32s} H={H(p):6.3f} Δ={doubling(p):.4f} (d/2)log2={d*LOG2/2:.4f} d[X;X]={ruzsa(p,p):.4f} δ_KB={I:.4f} H(W)={HW:.4f}")
