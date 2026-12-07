"""Frame identity, Hamming balls, random sets and finite Gaussian score flows."""
from finite_laws import *
print("Integer frame and conditioned Gaussian covariance")
M = np.array([[0,1,1,1],[1,0,1,-1],[1,-1,0,1],[1,1,-1,0]])
print("M M^T =\n", M @ M.T)
print("列和（Σ y_i の x_j の係数）:", M.sum(0), " => Σy_i = 3x1+x2+x3+x4 = S+2x1（S を固定しても定数でない）")
w = M @ np.ones(4)
print("w = M1 =", w, " w^T M =", w @ M, " => 3y1+y2+y3+y4 = 3S（任意の群）")
# 符号 ε で ε^T M ∝ 1 になるものが無いこと
ok = [e for e in itertools.product([1,-1], repeat=4) if len(set((np.array(e) @ M).tolist())) == 1]
print("ε∈{±1}^4 で ε^T M が定数ベクトルになるもの:", ok)
# Gauss: x iid N(0,1)。y | S の共分散
C = 3*np.eye(4) - np.outer(w, w)/4
print("Gauss の Cov(y | S) =\n", C)
print("J-I の枠（y_i=S-x_i）の Gram (J-I)(J-I)^T =\n", (np.ones((4,4))-np.eye(4)) @ (np.ones((4,4))-np.eye(4)).T)

print('Hamming 球 {0,e_i}（F2^n）：T*T の第2固有値、T3、点質量の比較')
eta = 1/9
for n in range(4, 9):
    N = 2**n; sub = f2_sub(n)
    mu = np.zeros(N); mu[0] = 1; mu[[1 << i for i in range(n)]] = 1; mu /= mu.sum()
    k = dist(sub, mu, mu)
    ev = TstarT_eigs(sub, mu)
    p12 = law_diff(sub, mu, mu); supp12 = p12 > 0
    # T3 係数（参照＝球そのもの）：台の外 x で f12(x)+eta f10(x) - (1+eta)/2、f10=f12
    coeffs = []
    for x in range(N):
        if mu[x] > 0: continue
        f12 = sum(mu[y] for y in range(N) if mu[y] > 0 and not supp12[x ^ y])
        coeffs.append((1+eta)*f12 - 0.5*(1+eta))
    # 参照が完全台なら f10=0
    coeffs_full = []
    for x in range(N):
        if mu[x] > 0: continue
        f12 = sum(mu[y] for y in range(N) if mu[y] > 0 and not supp12[x ^ y])
        coeffs_full.append(f12 - 0.5*(1+eta))
    # T2 の点質量の試験（参照＝球）：LHS=(1+eta) D(U_B||p12)、RHS=½(1+eta) D(δ0||μ)
    UB = mu.copy()
    D1 = float(np.sum(UB[UB > 0]*np.log(UB[UB > 0]/p12[UB > 0])))
    lhs = (1+eta)*D1; rhs = 0.5*(1+eta)*np.log(n+1)
    print(f"n={n}: k={k:.5f}, λ2={ev[1]:.6f} (予想 (n-1)/(2(n+1))={(n-1)/(2*(n+1)):.6f}), 1/2-λ2={0.5-ev[1]:.5f}, "
          f"T3 最小係数（参照=球）={min(coeffs):+.4f}, （参照=完全台）={min(coeffs_full):+.4f}, "
          f"T2 点質量: LHS={lhs:.4f} vs RHS={rhs:.4f} -> {'破れ(球は最小でない)' if lhs > rhs else '満たす'}")

print('Bern(p)（F2）：1/2-λ2 と k（Bern(p)^n は λ2 同じ、k は n 倍）')
sub1 = f2_sub(1)
for p in [0.3, 0.1, 0.03, 0.01, 0.001]:
    mu = np.array([1-p, p]); ev = TstarT_eigs(sub1, mu); k = dist(sub1, mu, mu)
    print(f"p={p}: 1/2-λ2={0.5-ev[1]:.6f}, k={k:.6f}, k/(1/2-λ2)={k/(0.5-ev[1]):.3f}, k/H={k/H(mu):.3f}  (n 次元で k は n 倍、λ2 不変)")

print('F2^n の密な乱数集合：4変数の条件つき対ごとの I と k')
rng = np.random.default_rng(0)
def wht(a):
    a = a.copy(); h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            x = a[i:i+h].copy(); y = a[i+h:i+2*h].copy(); a[i:i+h] = x+y; a[i+h:i+2*h] = x-y
        h *= 2
    return a
def conv_pow(mu, m):
    f = wht(mu); return np.clip(wht(f**m)/len(mu), 0, None)
for n, dens in [(10, 0.5), (12, 0.5), (12, 0.25), (14, 0.5)]:
    N = 2**n; A = rng.random(N) < dens; mu = A/A.sum()
    H1, H2, H3, H4 = H(mu), H(conv_pow(mu, 2)), H(conv_pow(mu, 3)), H(conv_pow(mu, 4))
    I12S = 2*H3 - H2 - H4       # I(x1:x2 | x1+x2+x3+x4)
    I1_3 = H4 - H3              # I(x1 : x1+..+x4) 参考
    k = H2 - H1
    print(f"n={n}, 密度 {dens}: k={k:.5f} (log(1/密度)={np.log(1/dens):.5f}), I(x_i:x_j|S)={I12S:.2e}, I(x_i : S)=H4-H3（参考）={I1_3:.2e}")

print('Z/m の巻きつけた Gauss（iid、参照=出発点、η=1/9）から流れを回した最終反復の k')
for m, sig in [(4, 0.8), (8, 1.2), (8, 2.0), (16, 2.5), (32, 4.0), (64, 8.0)]:
    x = np.arange(m); dd = np.minimum(x, m-x)
    g = np.exp(-dd**2/(2*sig**2)); g /= g.sum()
    sub = cyc_sub(m)
    mu = flow_iid(sub, g, g, 1/9, steps=3000)
    k = dist(sub, mu, mu)
    print(f"Z/{m}, σ={sig}: 最終反復の k={k:.6f}（½log2={0.5*LOG2:.6f}）, 最小質量 {mu.min():.2e}")

print('二分の仮説「λ2 が ½ に近い ⇒ k/H が大きい」（F2^n）と Z/m の比較')
rows = []
for n in [2, 3]:
    sub = f2_sub(n); N = 2**n
    for t in range(300):
        a = rng.dirichlet(np.ones(N)*rng.choice([0.05, 0.2, 1.0]))
        a = np.clip(a, 1e-12, None); a /= a.sum()
        ev = TstarT_eigs(sub, a); k = dist(sub, a, a)
        rows.append((0.5-ev[1], k/H(a), k, H(a)))
rows = np.array(rows)
for thr in [0.02, 0.05, 0.1]:
    sel = rows[rows[:, 0] < thr]
    print(f"F2^2,F2^3 乱数 600 本: 1/2-λ2 < {thr}: {len(sel)} 本, その k/H の最小 = {sel[:,1].min() if len(sel) else float('nan'):.3f}")
for m, sig in [(64, 8.0)]:
    x = np.arange(m); dd = np.minimum(x, m-x); g = np.exp(-dd**2/(2*sig**2)); g /= g.sum()
    ev = TstarT_eigs(cyc_sub(m), g); k = dist(cyc_sub(m), g, g)
    print(f"Z/{m} 巻きつけ Gauss σ={sig}: 1/2-λ2={0.5-ev[1]:.2e}, k/H={k/H(g):.3f}")
