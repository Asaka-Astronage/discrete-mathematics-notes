#!/usr/bin/env python3
"""空欄つき差行列の SAT 探索（行の大きさは可変、各大きさ c 本以下）。
対称性の除去：行は大きさの降順、行0 は台の上で全て 0（列ごとの平行移動 f_j -> f_j + φ で常に可能）、各行の最初の値は 0。
使い方: dmb_flex.py g s c Jmax [seed] [timeout] [tmin]   （tmin: 許す最小の行の大きさ、既定 2）"""

from pathlib import Path
from tempfile import TemporaryDirectory
import sys, subprocess, os, json

g = int(sys.argv[1])
s = int(sys.argv[2])
c = int(sys.argv[3])
J = int(sys.argv[4])
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
tmo = int(sys.argv[6]) if len(sys.argv) > 6 else 600
tmin = int(sys.argv[7]) if len(sys.argv) > 7 else 2
nv = 0


def new():
    global nv
    nv += 1
    return nv


cl = []
X = {(j, a, v): new() for j in range(J) for a in range(s) for v in range(g)}
P = {(j, a): new() for j in range(J) for a in range(s)}
GE = {}
for j in range(J):
    for a in range(s):
        cl.append([-P[j, a]] + [X[j, a, v] for v in range(g)])
        for v in range(g):
            cl.append([-X[j, a, v], P[j, a]])
            for w in range(v + 1, g):
                cl.append([-X[j, a, v], -X[j, a, w]])
            if v != 0:
                cl.append([-X[j, a, v]] + [P[j, b] for b in range(a)])
                if j == 0:
                    cl.append([-X[j, a, v]])
    S = [[None] * (s + 2) for _ in range(s + 1)]
    for i in range(1, s + 1):
        for k in range(1, i + 1):
            S[i][k] = new()
    for i in range(1, s + 1):
        p = P[j, i - 1]
        for k in range(1, i + 1):
            a1 = S[i - 1][k] if i - 1 >= k else None
            b1 = "T" if k == 1 else (S[i - 1][k - 1] if i - 1 >= k - 1 else None)
            cc = [-S[i][k]]
            if a1:
                cc.append(a1)
            if b1 == "T":
                cl.append(cc + [p])
            else:
                cl.append(cc + [p])
                cl.append(cc + [b1])
            if a1:
                cl.append([-a1, S[i][k]])
            if b1 == "T":
                cl.append([-p, S[i][k]])
            else:
                cl.append([-p, -b1, S[i][k]])
    for k in range(1, s + 1):
        GE[j, k] = S[s][k]
    # 大きさ 1..tmin-1 を禁止（0 は可）
    cl.append([-GE[j, 1], GE[j, tmin]])
for j in range(J - 1):
    for k in range(1, s + 1):
        cl.append([-GE[j + 1, k], GE[j, k]])
# 各大きさ c 本以下：行は降順なので、行 j と行 j+c が同じ大きさ t>=2 であってはならない
# 同じ大きさ <=> 全ての k で GE が一致。降順なので「GE[j+c,k] -> GE[j,k]」は既にあり、
# 行 j+c の大きさが t>=tmin のとき 行 j は t+1 以上でなければならない： GE[j+c,t] -> GE[j,t+1]
for j in range(J - c):
    for t in range(tmin, s + 1):
        if t + 1 <= s:
            cl.append([-GE[j + c, t], GE[j, t + 1]])
        else:
            cl.append([-GE[j + c, t]])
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
tag = f"flex_g{g}_s{s}_c{c}_J{J}_t{tmin}_seed{seed}"
Path("out").mkdir(exist_ok=True)
with TemporaryDirectory() as directory:
    cnf = Path(directory) / "search.cnf"
    with open(cnf, "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for q in cl:
            f.write(" ".join(map(str, q)) + " 0\n")
    print(
        f"g={g} s={s} c={c} J={J} tmin={tmin} vars={nv} clauses={len(cl)}", flush=True
    )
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
print("status:", status, flush=True)
if status == "SATISFIABLE":
    M = [[None] * s for _ in range(J)]
    for (j, a, v), x in X.items():
        if x in model:
            M[j][a] = v
    M = [r_ for r_ in M if any(v is not None for v in r_)]
    json.dump({"g": g, "s": s, "rows": M}, open(f"out/dmb_{tag}.json", "w"))
    for r_ in M:
        print(" ".join("." if v is None else str(v) for v in r_))
    import collections

    print(
        "行の大きさ:",
        dict(
            sorted(
                collections.Counter(sum(v is not None for v in r_) for r_ in M).items()
            )
        ),
    )
