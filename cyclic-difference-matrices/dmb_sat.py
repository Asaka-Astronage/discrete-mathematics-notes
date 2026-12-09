#!/usr/bin/env python3
"""空欄つき差行列（DM with blanks）の SAT 探索。
列 A（s 個）、群 Z_g、行 j は部分関数 f_j: D_j -> Z_g。
条件：各列対 a<a' と各 u in Z_g に、a,a' を両方含み f_j(a')-f_j(a)=u となる行がちょうど1本。
すると 点 = A x Z_g（n = s*g）、区画 = {(a, f_j(a)+c)} (c in Z_g) と 繊維 {a} x Z_g が線形空間（PBD）。
行の大きさを指定する（sizes: 大きさ -> 本数）。
使い方: dmb_sat.py g s "t:c,t:c,..." [seed] [timeout]
"""

from pathlib import Path
from tempfile import TemporaryDirectory
import sys, subprocess, itertools, os, json


def solve(g, s, spec, seed=0, tmo=600, quiet=False):
    global nv
    nv = 0
    rows = []
    for t, c in spec:
        rows += [t] * c
    J = len(rows)
    assert sum(t * (t - 1) for t in rows) == g * s * (s - 1), (
        sum(t * (t - 1) for t in rows),
        g * s * (s - 1),
    )
    nv = 0

    def new():
        global nv
        nv += 1
        return nv

    cl = []
    X = {(j, a, v): new() for j in range(J) for a in range(s) for v in range(g)}
    P = {(j, a): new() for j in range(J) for a in range(s)}
    for j in range(J):
        for a in range(s):
            cl.append([-P[j, a]] + [X[j, a, v] for v in range(g)])
            for v in range(g):
                cl.append([-X[j, a, v], P[j, a]])
                for w in range(v + 1, g):
                    cl.append([-X[j, a, v], -X[j, a, w]])
                # 対称性の除去：最初に現れる列の値は 0
                if v != 0:
                    cl.append([-X[j, a, v]] + [P[j, b] for b in range(a)])
        # 濃度 = rows[j]（逐次カウンタ）
        t = rows[j]
        # S[i][k]: 先頭 i 列のうち k 個以上が真
        S = [[None] * (t + 2) for _ in range(s + 1)]
        for i in range(1, s + 1):
            for k in range(1, min(i, t + 1) + 1):
                S[i][k] = new()
        for i in range(1, s + 1):
            p = P[j, i - 1]
            for k in range(1, min(i, t + 1) + 1):
                # S[i][k] <-> S[i-1][k] or (p and S[i-1][k-1])
                a1 = S[i - 1][k] if (i - 1 >= k) else None
                if k == 1:
                    b1 = "T"
                else:
                    b1 = S[i - 1][k - 1] if (i - 1 >= k - 1) else None
                # ->
                c = [-S[i][k]]
                if a1:
                    c.append(a1)
                if b1 == "T":
                    cl.append(c + [p])
                elif b1:
                    cl.append(c + [p])
                    cl.append(c + [b1])
                else:
                    if a1:
                        cl.append(c)
                    else:
                        cl.append(c)
                # <-
                if a1:
                    cl.append([-a1, S[i][k]])
                if b1 == "T":
                    cl.append([-p, S[i][k]])
                elif b1:
                    cl.append([-p, -b1, S[i][k]])
        cl.append([S[s][t]])
        if t + 1 <= s:
            cl.append([-S[s][t + 1]])
    D = {}
    for a in range(s):
        for b in range(a + 1, s):
            for u in range(g):
                ds = []
                for j in range(J):
                    d = new()
                    D[j, a, b, u] = d
                    ds.append(d)
                    cl.append([-d, P[j, a]])
                    cl.append([-d, P[j, b]])
                    for v in range(g):
                        cl.append([-X[j, a, v], -X[j, b, (v + u) % g], d])
                cl.append(ds)
                for i in range(J):
                    for k in range(i + 1, J):
                        cl.append([-ds[i], -ds[k]])
            for j in range(J):
                for u in range(g):
                    for w in range(u + 1, g):
                        cl.append([-D[j, a, b, u], -D[j, a, b, w]])
    # 同じ大きさの行の対称性は放置
    tag = f"g{g}_s{s}_" + "_".join(f"{t}x{c}" for t, c in spec) + f"_seed{seed}"
    Path("out").mkdir(exist_ok=True)
    with TemporaryDirectory() as directory:
        cnf = Path(directory) / "search.cnf"
        with open(cnf, "w") as f:
            f.write(f"p cnf {nv} {len(cl)}\n")
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        if not quiet:
            print(f"g={g} s={s} J={J} vars={nv} clauses={len(cl)}", flush=True)
        r = subprocess.run(
            ["kissat", "-q", f"--seed={seed}", f"--time={tmo}", cnf],
            capture_output=True,
            text=True,
        )
    model = set()
    status = None
    for line in r.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:]
        if line.startswith("v "):
            model.update(int(x) for x in line[2:].split())
    if not quiet:
        print("status:", status, flush=True)
    if status == "SATISFIABLE":
        M = [[None] * s for _ in range(J)]
        for (j, a, v), x in X.items():
            if x in model:
                M[j][a] = v
        json.dump({"g": g, "s": s, "rows": M}, open(f"out/dmb_{tag}.json", "w"))
        if not quiet:
            for r_ in M:
                print(" ".join("." if v is None else str(v) for v in r_))
    return status


if __name__ == "__main__":
    g = int(sys.argv[1])
    s = int(sys.argv[2])
    spec = [tuple(map(int, x.split(":"))) for x in sys.argv[3].split(",")]
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    tmo = int(sys.argv[5]) if len(sys.argv) > 5 else 600
    solve(g, s, spec, seed, tmo)
