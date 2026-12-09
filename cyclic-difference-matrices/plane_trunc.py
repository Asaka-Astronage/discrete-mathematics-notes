#!/usr/bin/env python3
"""射影平面 PG(2,q) の点集合 S への切り詰め：分散の恒等式（有理数で厳密）と最大の重複。
q は素数 p、または p^2（p≡3 mod 4、F_p[i]）。族：
 random   : 密度 δ の無作為
 pencil   : 1点 O を通る直線 ℓ_i に割合 i/q を残す（束ごとに違う切り詰め）
 box      : AG(2,p) の箱 {x<a, y<b}（順序構造）
 tri      : AG(2,p) の三角 {x+y<p}（整数として）
 classes  : アフィン平面＋無限遠点を平行類の半分だけ足す、アフィン部分は無作為
 baerc    : PG(2,p^2) から Baer 部分平面 PG(2,p) を抜いた残り
 baerstrip: PG(2,p^2) のアフィン点で x 座標が F_p に入るもの（部分体の帯）
 hill     : 無作為から始めて最大の重複を下げる山登り
CSV gives the exact variance over all ambient lines and multiplicities of proper traces of size at least two.
"""

import sys, random, collections, math
from fractions import Fraction as Fr


class Fp:
    def __init__(s, p):
        s.p = p
        s.q = p
        s.els = list(range(p))
        s.zero = 0
        s.one = 1

    def add(s, a, b):
        return (a + b) % s.p

    def mul(s, a, b):
        return (a * b) % s.p

    def sub(s, a):
        return a < s.p


class Fp2:
    def __init__(s, p):
        assert p % 4 == 3
        s.p = p
        s.q = p * p
        s.els = [(a, b) for a in range(p) for b in range(p)]
        s.zero = (0, 0)
        s.one = (1, 0)

    def add(s, a, b):
        return ((a[0] + b[0]) % s.p, (a[1] + b[1]) % s.p)

    def mul(s, a, b):
        return ((a[0] * b[0] - a[1] * b[1]) % s.p, (a[0] * b[1] + a[1] * b[0]) % s.p)

    def sub(s, a):
        return a[1] == 0


def plane(F):
    z, o = F.zero, F.one
    pts = (
        [(o, y, w) for y in F.els for w in F.els]
        + [(z, o, w) for w in F.els]
        + [(z, z, o)]
    )
    idx = {pt: i for i, pt in enumerate(pts)}
    lines = []
    for a, b, c in pts:
        L = [
            i
            for i, (x, y, w) in enumerate(pts)
            if F.add(F.add(F.mul(a, x), F.mul(b, y)), F.mul(c, w)) == z
        ]
        lines.append(L)
    return pts, idx, lines


def stats(name, q, pts, lines, S, quiet=False):
    N = len(pts)
    n = len(S)
    inS = [False] * N
    for i in S:
        inS[i] = True
    X = [sum(1 for i in L if inS[i]) for L in lines]
    mean = Fr(sum(X), N)
    var = Fr(sum(x * x for x in X), N) - mean * mean
    formula = Fr(n * q, N) * (1 - Fr(n, N))
    dist = collections.Counter(x for x in X if x >= 2)
    M = max(dist.values()) if dist else 0
    m2 = sum(dist.values())
    assert var == formula
    if not quiet:
        print(f"{name},{q},{n},{m2},{len(dist)},{M},{var}")
    return M


def run(q):
    if q not in (9, 49) and (
        q < 2 or any(q % k == 0 for k in range(2, math.isqrt(q) + 1))
    ):
        raise ValueError("supply a prime order, 9, or 49")
    if q in (9, 49):
        p = int(round(q**0.5))
        F = Fp2(p)
    else:
        F = Fp(q)
        p = q
    pts, idx, lines = plane(F)
    N = len(pts)
    for d in (0.3, 0.5, 0.7):
        S = random.sample(range(N), int(d * N))
        stats(f"random{d}", q, pts, lines, S)
    # pencil: O=(0,0,1)。O を通る直線は a x + b y = 0
    O = idx[(F.zero, F.zero, F.one)]
    pen = [L for L in lines if O in L]
    S = []
    for i, L in enumerate(pen):
        rest = [x for x in L if x != O]
        S += rest[: max(0, (i * len(rest)) // max(1, len(pen) - 1))]
    stats("pencil", q, pts, lines, S)
    if isinstance(F, Fp):
        a = b = (2 * p) // 3
        S = [idx[(1, y, w)] for y in range(a) for w in range(b)]
        stats("box", q, pts, lines, S)
        S = [idx[(1, y, w)] for y in range(p) for w in range(p) if y + w < p]
        stats("tri", q, pts, lines, S)
        S = [
            idx[(1, y, w)]
            for y in range(p)
            for w in range(p)
            if (y * y + w * w) % p < p // 2
        ]
        stats("quad", q, pts, lines, S)
        S = [
            idx[(1, y, w)] for y in range(p) for w in range(p) if random.random() < 0.5
        ] + [idx[(0, 1, w)] for w in range(p // 2)]
        stats("classes", q, pts, lines, S)
    else:
        S = [
            i
            for i, (x, y, w) in enumerate(pts)
            if not (F.sub(x) and F.sub(y) and F.sub(w))
        ]
        stats("baerc", q, pts, lines, S)
        S = [i for i, (x, y, w) in enumerate(pts) if x == F.one and F.sub(y)]
        stats("baerstrip", q, pts, lines, S)
        S = [
            i for i, (x, y, w) in enumerate(pts) if x == F.one and (y[1] < (p + 1) // 2)
        ]
        stats("halfstrip", q, pts, lines, S)
    if N <= 400:
        # 山登り：1点の出し入れで最大の重複を下げる
        best = None
        for start in range(3):
            inS = [random.random() < 0.5 for _ in range(N)]
            ptl = [[] for _ in range(N)]
            for li, L in enumerate(lines):
                for i in L:
                    ptl[i].append(li)
            X = [sum(1 for i in L if inS[i]) for L in lines]

            def score(X):
                d = collections.Counter(x for x in X if x >= 2)
                v = sorted(d.values(), reverse=True)
                return (v[0] if v else 0, sum(c * c for c in v))

            cur = score(X)
            for it in range(6000):
                i = random.randrange(N)
                dlt = -1 if inS[i] else 1
                for li in ptl[i]:
                    X[li] += dlt
                sc = score(X)
                if sc <= cur and sum(inS) + dlt >= N // 5:
                    cur = sc
                    inS[i] = not inS[i]
                else:
                    for li in ptl[i]:
                        X[li] -= dlt
            S = [i for i in range(N) if inS[i]]
            M = stats("hill", q, pts, lines, S, quiet=True)
            if best is None or M < best[0]:
                best = (M, S)
        stats("hill", q, pts, lines, best[1])


if __name__ == "__main__":
    series = (
        [[int(x) for x in sys.argv[1:]]]
        if sys.argv[1:]
        else [[7, 9, 11, 13, 17, 19], [23, 31, 43, 49]]
    )
    print("family,q,points,blocks,distinct_sizes,max_multiplicity,variance_all_lines")
    for orders in series:
        random.seed(734)
        for q in orders:
            run(q)
