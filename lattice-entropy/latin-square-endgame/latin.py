# 終盤の型（3-net = ラテン方陣 L、係数 alpha(行)+beta(列)+gamma(L の記号) ≡ 0 mod q）で
# alpha が非定数になれる最小の n を、整数だけの計算で調べる（全探索・F_p 上の線形代数）。
import itertools, sys

def reduced_latin(n):
    # 第1行・第1列が 0..n-1 の順のラテン方陣を全部（バックトラック）
    L = [[-1]*n for _ in range(n)]
    for j in range(n): L[0][j] = j
    for i in range(n): L[i][0] = i
    out = []
    def rec(pos):
        if pos == n*n:
            out.append([row[:] for row in L]); return
        i, j = divmod(pos, n)
        if i == 0 or j == 0: rec(pos+1); return
        used = set(L[i][:j]) | {L[r][j] for r in range(i)}
        for s in range(n):
            if s not in used:
                L[i][j] = s; rec(pos+1); L[i][j] = -1
    rec(0)
    return out

def nullspace_mod_p(rows, ncols, p):
    # 行列 rows (整数) の F_p 上の零空間の基底
    M = [[x % p for x in r] for r in rows]
    piv = []; r = 0
    for c in range(ncols):
        pr = next((k for k in range(r, len(M)) if M[k][c]), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], p-2, p)
        M[r] = [(x*inv) % p for x in M[r]]
        for k in range(len(M)):
            if k != r and M[k][c]:
                f = M[k][c]; M[k] = [(a - f*b) % p for a, b in zip(M[k], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [0]*ncols; v[f] = 1
        for k, c in enumerate(piv): v[c] = (-M[k][f]) % p
        basis.append(v)
    return basis

def prime_case(n, p, squares):
    # 未知数 alpha_0..alpha_{n-1}, beta_0.., gamma_0..（3n 個）、式 alpha_i+beta_j+gamma_{L(i,j)} = 0
    nonconst = 0
    for L in squares:
        rows = []
        for i in range(n):
            for j in range(n):
                r = [0]*(3*n); r[i] += 1; r[n+j] += 1; r[2*n+L[i][j]] += 1; rows.append(r)
        B = nullspace_mod_p(rows, 3*n, p)
        # alpha が非定数の解があるか：基底のどれかで alpha が非定数
        if any(len({v[i] for i in range(n)}) > 1 for v in B):
            nonconst += 1
    return nonconst

def composite_case(n, q, squares):
    # 全探索。alpha_0=beta_0=0 に正規化（定数は gamma に吸収）、gamma は第0行から決まる
    best = {}
    for L in squares:
        for a in itertools.product(range(q), repeat=n-1):
            al = (0,)+a
            if len(set(al)) == 1: continue
            for b in itertools.product(range(q), repeat=n-1):
                be = (0,)+b
                ga = [None]*n
                ok = True
                for i in range(n):
                    for j in range(n):
                        s = L[i][j]; v = (-al[i]-be[j]) % q
                        if ga[s] is None: ga[s] = v
                        elif ga[s] != v: ok = False; break
                    if not ok: break
                if ok:
                    import math
                    g = 0
                    for x in al: g = math.gcd(g, x)
                    D = q // math.gcd(g, q)  # alpha の差が生成する部分群の位数
                    best[D] = best.get(D, 0) + 1
    return best

if __name__ == "__main__":
    sq = {n: reduced_latin(n) for n in range(2, 7)}
    print("reduced Latin squares:", {n: len(v) for n, v in sq.items()})
    for p in [3, 5, 7, 11, 13]:
        line = []
        for n in range(2, 7):
            c = prime_case(n, p, sq[n])
            line.append(f"n={n}:{c}/{len(sq[n])}")
        print(f"p={p}: squares with nonconstant alpha  " + "  ".join(line))
    for q, n in [(9, 3), (9, 4), (4, 2), (4, 3), (8, 2), (8, 4)]:
        print(f"q={q}, n={n}: nonconstant-alpha solutions by |<diff alpha>| :", composite_case(n, q, sq[n]))
