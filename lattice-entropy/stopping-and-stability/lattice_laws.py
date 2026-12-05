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
    """Raghavan の (1) の文面どおりの反例：(Bernoulli(p) を d−1 個, 二項 B(n))。"""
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
    yield "Bernoulli(0.01)×B40（(1) の反例）", bernoulli_counterexample(2, 0.01), 2
    yield "直線＋外に1%", line_plus_point(), 2
    yield "Beatty (k,⌊k√2⌋)", beatty(200), 2
    yield "一様 20×20", uniform_box(20, 20), 2

def gauss1(sigma, mean=0.0, R=None):
    """Z の離散 Gauss。台は平均のまわり |x − mean| ≤ R。"""
    R = R or int(8 * sigma) + 2
    c = int(round(mean))
    return norm({(x,): math.exp(-((x - mean) ** 2) / (2 * sigma ** 2)) for x in range(c - R, c + R + 1)})
def scale(p, s):
    return {tuple(s * t for t in k): v for k, v in p.items()}
def mix(ps, ws):
    out = defaultdict(float)
    for p, w in zip(ps, ws):
        for k, v in p.items(): out[k] += w * v
    return norm(dict(out))
def standard_suite():
    """（名前, 分布, 期待される性質）。期待は人が読む目印（'等号の例' は δ_KB=0 など、正準な物差しで零になるべきもの）。"""
    yield "点質量", {(0,): 1.0}, "等号の例（決定的）"
    yield "Bernoulli(0.1)", {(0,): 0.9, (1,): 0.1}, "比較族の分布"
    yield "離散Gauss σ=0.7 平均0.3", gauss1(0.7, 0.3), "比較族の分布"
    yield "離散Gauss σ=3", gauss1(3.0), "比較族の分布"
    yield "異方的な積 Gauss σ=(0.3,4)", product(gauss1(0.3), gauss1(4.0)), "等号の例（2次元、片方ほぼ点質量）"
    yield "2G（σ=3、偶数格子）", scale(gauss1(3.0), 2), "格子の選び方で値が変わる例"
    yield "Sidon 一様 {0,1,3,7,12,20}", norm({(x,): 1.0 for x in (0, 1, 3, 7, 12, 20)}), "構造なし（倍化大）"
    yield "Gauss σ=3＋塵（±2^j に計1%）", mix([gauss1(3.0), norm({(s * 2 ** j,): 1.0 for j in range(4, 8) for s in (1, -1)})], [0.99, 0.01]), "塵に頑健か"
    yield "二峰（σ=2 の Gauss を ±40、同じ偶奇）", mix([gauss1(2.0, -40), gauss1(2.0, 40)], [0.5, 0.5]), "対数凹でない・δ 小の候補"
    yield "CFP 型（0.97·G_2＋0.03·G_12）", mix([gauss1(2.0), gauss1(12.0)], [0.97, 0.03]), "W2 で遠く Ruzsa で近い候補"
def run_suite(metric, name="metric", tol=1e-9, zero_on_equality=False, eq_tol=1e-6):
    """metric(p) -> float（1変数の物差し）を一式に通して表を出し、負の値・NaN・非有限を警告として返す。
    zero_on_equality=True なら、目印が「等号の例」の分布で |値| > eq_tol を警告する（等号の族で零になるべき物差し用。
    ただし「比較分布が存在して不等式を満たす」型の主張では零にならないのが正しいこともある、例は Bern(0.1)）。"""
    rows, warns = [], []
    for nm, p, note in standard_suite():
        try:
            v = metric(p)
        except Exception as e:
            v = float("nan"); warns.append(f"{nm}: 例外 {e}")
        if not (isinstance(v, float) or isinstance(v, int)) or v != v or abs(v) == float("inf"):
            warns.append(f"{nm}: 値が数でない（{v}）")
        elif v < -tol:
            warns.append(f"{nm}: 負の値 {v:.3g}（非負の距離として使えない）")
        elif zero_on_equality and note.startswith("等号の例") and abs(v) > eq_tol:
            warns.append(f"{nm}: 等号の例なのに値 {v:.3g}（零になるべき物差しなら定義か実装を疑う）")
        rows.append((nm, v, note))
    print(f"| 分布 | {name} | 目印 |\n|---|---:|---|")
    for nm, v, note in rows: print(f"| {nm} | {v:.6g} | {note} |")
    for w in warns: print("警告:", w)
    return rows, warns
