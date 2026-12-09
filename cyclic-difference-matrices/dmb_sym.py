#!/usr/bin/env python3
"""位数3の対称性つきの空欄つき差行列（各大きさちょうど3本＝1軌道）の SAT 探索。
族: minus  s=g-1, 行の大きさ 2..g-1 を各3本
     zero   s=g,   2..g-1 を各3本 + 全列の行2本 (0 と a↦a)       （u≠1 のみ）
     plus   s=g+1, 2..g を各3本 + 全列の零行1本
対称性: 行 f ↦ u·f∘π^{-1}。u≠1（u^3=1 mod g）のとき列は Z_g の剰余で π(a)=u·a（plus は ∞ を固定）。
        u=1 のとき π は列 0..s-1 の 3-巡回の積（余りは固定点）。
使い方: dmb_sym.py g family u [seed] [timeout]"""

from pathlib import Path
from tempfile import TemporaryDirectory
import sys, subprocess, os, json, collections

g = int(sys.argv[1])
fam = sys.argv[2]
u = int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
tmo = int(sys.argv[5]) if len(sys.argv) > 5 else 600
if u != 1:
    assert pow(u, 3, g) == 1
    if fam == "minus":
        cols = [a for a in range(1, g)]
    elif fam == "zero":
        cols = list(range(g))
    else:
        cols = list(range(g)) + ["inf"]
    pi = {a: (a if a == "inf" else (u * a) % g) for a in cols}
    assert set(pi.values()) == set(cols)
else:
    s_ = {"minus": g - 1, "plus": g + 1}[fam]
    cols = list(range(s_))
    pi = {}
    for a in cols:
        base = a - a % 3
        pi[a] = base + (a % 3 + 1) % 3 if base + 2 < s_ else a
s = len(cols)
ci = {a: i for i, a in enumerate(cols)}
pinv = {pi[a]: a for a in cols}
uinv = pow(u, -1, g) if u != 1 else 1
sizes = {"minus": range(2, g), "zero": range(2, g), "plus": range(2, g + 1)}[fam]
base = list(sizes)
B = len(base)
nv = 0


def new():
    global nv
    nv += 1
    return nv


cl = []
X = {(b, a, v): new() for b in range(B) for a in cols for v in range(g)}
P = {(b, a): new() for b in range(B) for a in cols}
for b in range(B):
    for i, a in enumerate(cols):
        cl.append([-P[b, a]] + [X[b, a, v] for v in range(g)])
        for v in range(g):
            cl.append([-X[b, a, v], P[b, a]])
            for w in range(v + 1, g):
                cl.append([-X[b, a, v], -X[b, a, w]])
            if v != 0:
                cl.append([-X[b, a, v]] + [P[b, c] for c in cols[:i]])
    t = base[b]
    S = [[None] * (t + 2) for _ in range(s + 1)]
    for i in range(1, s + 1):
        for k in range(1, min(i, t + 1) + 1):
            S[i][k] = new()
    for i in range(1, s + 1):
        p = P[b, cols[i - 1]]
        for k in range(1, min(i, t + 1) + 1):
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
    cl.append([S[s][t]])
    if t + 1 <= s:
        cl.append([-S[s][t + 1]])
# 全ての行： (b,i) i=0,1,2 は別名。 行(b,i)(a) = u^i f_b(pi^{-i} a)
rows = []  # 各行は 関数 a -> (存在リテラル, {v: リテラル}) 、または定数行


def lit_row(b, i):
    d = {}
    for a in cols:
        a0 = a
        for _ in range(i):
            a0 = pinv[a0]
        mul = pow(u, i, g)
        d[a] = (P[b, a0], {(mul * v) % g: X[b, a0, v] for v in range(g)})
    return d


for b in range(B):
    for i in range(3):
        rows.append(lit_row(b, i))
TRUE = new()
cl.append([TRUE])


def const_row(fn):
    return {
        a: (TRUE, {v: (TRUE if v == fn(a) else -TRUE) for v in range(g)}) for a in cols
    }


if fam == "zero":
    rows.append(const_row(lambda a: 0))
    rows.append(const_row(lambda a: a % g))
if fam == "plus":
    rows.append(const_row(lambda a: 0))
J = len(rows)
for x in range(s):
    for y in range(x + 1, s):
        a, b_ = cols[x], cols[y]
        Dm = {}
        for uu in range(g):
            ds = []
            for j in range(J):
                d = new()
                Dm[j, uu] = d
                ds.append(d)
                cl.append([-d, rows[j][a][0]])
                cl.append([-d, rows[j][b_][0]])
                for v in range(g):
                    cl.append([-rows[j][a][1][v], -rows[j][b_][1][(v + uu) % g], d])
            cl.append(ds)
            for i in range(J):
                for k in range(i + 1, J):
                    cl.append([-ds[i], -ds[k]])
        for j in range(J):
            for uu in range(g):
                for w in range(uu + 1, g):
                    cl.append([-Dm[j, uu], -Dm[j, w]])
tag = f"sym_g{g}_{fam}_u{u}_seed{seed}"
Path("out").mkdir(exist_ok=True)
with TemporaryDirectory() as directory:
    cnf = Path(directory) / "search.cnf"
    with open(cnf, "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for q in cl:
            f.write(" ".join(map(str, q)) + " 0\n")
    print(
        f"g={g} fam={fam} u={u} s={s} rows={J} vars={nv} clauses={len(cl)}", flush=True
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
    M = []
    for rw in rows:
        r_ = []
        for a in cols:
            p, vals = rw[a]
            if p in model:
                r_.append([v for v, l in vals.items() if l in model][0])
            else:
                r_.append(None)
        M.append(r_)
    json.dump(
        {"g": g, "s": s, "rows": M, "cols": [str(c) for c in cols]},
        open(f"out/dmb_{tag}.json", "w"),
    )
    for r_ in M:
        print(" ".join("." if v is None else str(v) for v in r_))
    print(
        "行の大きさ:",
        dict(
            sorted(
                collections.Counter(sum(v is not None for v in r_) for r_ in M).items()
            )
        ),
    )
