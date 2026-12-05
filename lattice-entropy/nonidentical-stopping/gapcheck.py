import numpy as np, math
h = lambda t: 0.0 if t <= 0 or t >= 1 else -t * math.log(t) - (1 - t) * math.log(1 - t)
worst = (9, None)
for t1 in np.concatenate([np.logspace(-12, -1, 400)]):
    for t2 in np.concatenate([[0.0], np.logspace(-14, 0, 500) * t1]):
        s = t1 + t2 - 2 * t1 * t2; A = h(s) - t1 * t2 * math.log(2) - 5 / 9 * (h(t1) + h(t2))
        v = A / h(t1)
        if v < worst[0]: worst = (v, (t1, t2, A))
print("格子での min A/h(t1) =", worst)
rng = np.random.default_rng(0); H = lambda p: float(-(p[p > 0] * np.log(p[p > 0])).sum()); mn = 9
for trial in range(20000):
    n1, n2 = rng.integers(1, 40, 2); t1, t2 = 0.1 * rng.random() ** rng.integers(1, 6), 0.1 * rng.random() ** rng.integers(1, 6)
    def mk(n, t):
        p = np.zeros(81); idx = rng.choice(np.r_[0:40, 41:81], n, replace=False); w = rng.random(n) ** rng.integers(1, 4); p[idx] = t * w / w.sum(); p[40] = 1 - t; return p
    p1, p2 = mk(n1, t1), mk(n2, t2); B = np.convolve(p1, p2[::-1]); v = (H(B) - 5 / 9 * (H(p1) + H(p2))) / (H(p1) + H(p2)); mn = min(mn, v)
print("乱数 2万対での min (H(B) - (5/9)(H1+H2))/(H1+H2) =", mn)
