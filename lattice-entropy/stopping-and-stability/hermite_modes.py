from fractions import Fraction as Fr
from math import factorial
import itertools, numpy as np
V = 'SPQZ'
def comps(n):
    for aS in range(n+1):
        for aP in range(n+1-aS):
            for aQ in range(n+1-aS-aP):
                yield dict(S=aS, P=aP, Q=aQ, Z=n-aS-aP-aQ)
def forms(n):
    """各量の二次形式（a1,a2 の 2x2 行列、Fraction）"""
    out = {}
    def cmi(A, B, C):
        D = [v for v in V if v not in (A, B, C)][0]
        M = [[Fr(0)]*2 for _ in range(2)]
        for al in comps(n):
            if al[D] or al[A] == 0 or al[B] == 0: continue
            w = Fr(factorial(n), np.prod([factorial(al[v]) for v in V]).item()) / Fr(4)**n
            c1 = 1 + (-1)**(al['Z']+al['Q']); c2 = (-1)**(al['P']+al['Q']) + (-1)**(al['Z']+al['P'])
            c = [c1, c2]
            for i in range(2):
                for j in range(2): M[i][j] += Fr(1, 2) * w * c[i] * c[j]
        return M
    out['m'] = cmi('P', 'Q', 'S')  # I(P;Q): 条件 S は「残り」の扱いにしないので別に
    return out
def q2(n, A, B, C=None):
    """I(A;B|C)_2 の 2x2 形式。C=None は I(A;B)（他の2変数を周辺化）"""
    keep = {A, B} | ({C} if C else set())
    M = [[Fr(0)]*2 for _ in range(2)]
    for al in comps(n):
        if any(al[v] for v in V if v not in keep): continue
        if al[A] == 0 or al[B] == 0: continue
        w = Fr(factorial(n), int(np.prod([factorial(al[v]) for v in V]))) / Fr(4)**n
        c = [1 + (-1)**(al['Z']+al['Q']), (-1)**(al['P']+al['Q']) + (-1)**(al['Z']+al['P'])]
        for i in range(2):
            for j in range(2): M[i][j] += Fr(1, 2) * w * c[i] * c[j]
    return M
def ev(M, a): return sum(M[i][j]*a[i]*a[j] for i in range(2) for j in range(2))
def closed(n):
    e = 1 if n % 2 == 0 else 0
    m = Fr(e) * Fr(4, 2**n) * (1 - Fr(4, 2**n))
    J = 8 * Fr(1, 4**n) * (Fr(3**n + 3*(-1)**n, 4) - e*(2**n - 1))
    Jp = 8 * Fr(1, 4**n) * (Fr(3**n + 2 + (-1)**n, 4) - 2**(n-1)*(1+e) + e)
    SJ = 24 * Fr(1, 4**n) * (Fr(3**n + 1 + 2*(-1)**n, 2) - 2**(n-1) - e*(3*2**(n-1) - 2))
    return m, J, Jp, SJ
print("n | m2 J3 J1' ΣJ (数え上げ, iid a=(1,1) ただし u=h_n なので a=(1,1)) | 閉じた式と一致? | m/ΣJ | 非 iid の一般化固有値 max m/ΣJ, max m/J3")
best = (0, None); bestni = (0, None)
for n in range(1, 21):
    forms_ = dict(m=q2(n, 'P', 'Q'), J1=q2(n, 'Z', 'Q', 'P'), J2=q2(n, 'Z', 'P', 'Q'), J3=q2(n, 'P', 'Q', 'Z'),
                  J1p=q2(n, 'S', 'P', 'Q'), J2p=q2(n, 'S', 'Q', 'P'), J3p=q2(n, 'S', 'Z', 'P'))
    SJM = [[sum(forms_[k][i][j] for k in ('J1','J2','J3','J1p','J2p','J3p')) for j in range(2)] for i in range(2)]
    a = (1, 1)
    vals = {k: ev(M, a) for k, M in forms_.items()}; SJ = ev(SJM, a)
    cm, cJ, cJp, cSJ = closed(n)
    ok = (vals['m'] == cm and vals['J3'] == cJ and vals['J1'] == cJ and vals['J2'] == cJ and vals['J1p'] == cJp and vals['J2p'] == cJp and vals['J3p'] == cJp and SJ == cSJ)
    r = (vals['m'] / SJ) if SJ else None
    if r is not None and r > best[0]: best = (r, n)
    Mm = np.array([[float(x) for x in row] for row in forms_['m']]); Ms = np.array([[float(x) for x in row] for row in SJM]); M3 = np.array([[float(x) for x in row] for row in forms_['J3']])
    gmax = None; g3 = None
    if np.linalg.matrix_rank(Ms) == 2:
        gmax = max(np.linalg.eigvals(np.linalg.solve(Ms, Mm)).real)
    if np.linalg.matrix_rank(M3) == 2:
        g3 = max(np.linalg.eigvals(np.linalg.solve(M3, Mm)).real)
    if gmax is not None and gmax > bestni[0]: bestni = (gmax, n)
    print(n, vals['m'], vals['J3'], vals['J1p'], SJ, ok, (float(r) if r is not None else None), gmax, g3)
print("iid の最大 m2/ΣJ2 =", best, " 非 iid（同じ基底）の最大 =", bestni)
