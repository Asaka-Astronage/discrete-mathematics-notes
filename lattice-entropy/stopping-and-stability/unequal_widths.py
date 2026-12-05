from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 60
L = dict(S=[1, 1, 1, 1], P=[1, -1, 1, -1], Q=[1, -1, -1, 1], Z=[1, 1, -1, -1])
def inv(M):
    n = len(M); A = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f*y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]
def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def Kmat(W, s):
    C = [[s[i]**2 if i == j else Fr(0) for j in range(4)] for i in range(4)]
    A = [[Fr(x) for x in L[c]] for c in W]
    K = mm(mm(mm(C, T(A)), inv(mm(mm(A, C), T(A)))), mm(A, C))
    return [[K[i][j] / (s[i]*s[j]) for j in range(4)] for i in range(4)]
idx = [[0, 2], [1, 3]]
def form(K, n): return [[sum(K[p][q]**n for p in idx[i] for q in idx[j]) for j in range(2)] for i in range(2)]
def sub(A, B, c=1): return [[A[i][j] - c*B[i][j] for j in range(2)] for i in range(2)]
def add(A, B): return [[A[i][j] + B[i][j] for j in range(2)] for i in range(2)]
def gmax(N, D):
    detD = D[0][0]*D[1][1] - D[0][1]*D[1][0]
    if detD <= 0: return None if (D[0][0] <= 0 and D[1][1] <= 0) else 'D 非正定値'
    a = detD; b = -(N[0][0]*D[1][1] + N[1][1]*D[0][0] - N[0][1]*D[1][0] - N[1][0]*D[0][1]); c = N[0][0]*N[1][1] - N[0][1]*N[1][0]
    disc = b*b - 4*a*c
    return (Decimal(-b.numerator)/Decimal(b.denominator) + (Decimal(disc.numerator)/Decimal(disc.denominator)).sqrt()) / (2*Decimal(a.numerator)/Decimal(a.denominator))
for r in (Fr(11, 10), Fr(4, 3), Fr(3, 2), Fr(2), Fr(4)):
    s = [Fr(1), r, Fr(1), r]
    Kc = {W: Kmat(W, s) for W in ('P', 'Q', 'Z', 'PQ', 'PZ', 'PQZ', 'QZ')}
    rho = (1 - r*r)/(1 + r*r); tgt = (1 + rho**2)/(1 - rho**2)
    best = (0, None); best3 = (0, None); bad = []
    for n in range(3, 61):
        N = {W: form(Kc[W], n) for W in Kc}
        def I(A, B, AB): return [[(N[AB][i][j] - N[A][i][j] - N[B][i][j]) / 2 for j in range(2)] for i in range(2)]
        m = I('P', 'Q', 'PQ'); x = I('P', 'Z', 'PZ'); Tt = I('P', 'QZ', 'PQZ')
        num = add(m, x); den = sub([[2*Tt[i][j] for j in range(2)] for i in range(2)], num); J3 = sub(Tt, x)
        g = gmax(num, den); h = gmax(m, J3)
        if isinstance(g, str) or isinstance(h, str): bad.append(n); continue
        if g is not None and g > best[0]: best = (g, n)
        if h is not None and h > best3[0]: best3 = (h, n)
    print("r=%s ρ=%.4f (1+ρ²)/(1-ρ²)=%s≈%.10f  sup_n (m+x)/(J2+J3)=%.10f (n=%s)  sup_n m/J3=%.10f (n=%s)  r²=%s  非正定値の n=%s" % (r, float(rho), tgt, float(tgt), best[0], best[1], best3[0], best3[1], r*r, bad), flush=True)
