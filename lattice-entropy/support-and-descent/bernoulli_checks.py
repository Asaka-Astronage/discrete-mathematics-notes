# 査読用の独立検算（T5）。nats。
import numpy as np, itertools, math
rng=np.random.default_rng(20261207)
L=math.log(2)
def H(p):
    p=np.asarray(p,float).ravel(); p=p[p>0]; return float(-(p*np.log(p)).sum())
def h(p): return H([p,1-p])
out=[]
def say(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)

# ---- 補題 F, F' (F2) ----
ps=np.linspace(0,1,1201)
worstF=9; worstFp=9; worst_case=None
for p1 in ps:
    q=p1*(1-ps)+(1-p1)*ps
    Hz=np.array([h(x) for x in q]); H1=h(p1); H2=np.array([h(x) for x in ps])
    Hb=(H1+H2)/2; M=L-Hb; k=Hz-Hb
    m=np.minimum(Hb,M); msk=m>1e-9
    r=(k[msk]/m[msk]).min()
    if r<worstF: worstF=r; worst_case=(p1,ps[msk][np.argmin(k[msk]/m[msk])])
    worstFp=min(worstFp,(k-(1-2*M)*M).min())
say(f"LemmaF: min k/min(Hbar,L-Hbar) on 1201^2 grid = {worstF:.6f} at {worst_case} (paper bound 0.25)")
say(f"LemmaF': min k-(1-2M)M = {worstFp:.3e}")
# 級数の評価の段：w1=1-eps の最悪（w_m=w1^m を想定せず、実際の a=b の場合）で sum c_m (w_m-1/4)(1-w_m)
cm=lambda m:1/(2*m*(2*m-1))
mins=9
for eps in np.linspace(1e-4,0.2499,400):
    # 正の項を最小化：A=B（w_m=w1^m 等号）が最悪寄り。a!=b の場合も格子で
    for s in np.linspace(0,1,21):
        # a^2=1-eps+d, b^2=1-eps-d
        d=s*min(eps,1-(1-eps))
        x,y=1-eps+d,1-eps-d
        if x>1 or y<0: continue
        S=sum(cm(m)*((x**m+y**m)/2-0.25)*(1-(x**m+y**m)/2) for m in range(1,4000))
        mins=min(mins,S/eps)
say(f"LemmaF series step: min over eps,(a,b) of [sum c_m(w_m-1/4)(1-w_m)]/eps = {mins:.4f} (paper: >= 1/4-1/12.6 = {0.25-1/12.6:.4f})")
# 補題の段の定数
mstar=lambda e:3*math.log(4)/(4*e)
say(f"m*(1/4)={mstar(0.25):.4f}, (m*-1)/m* at eps=1/4: {(mstar(0.25)-1)/mstar(0.25):.4f}, 16*0.759*3log4/4={16*0.759*3*math.log(4)/4:.3f}")

# ---- 定理 n=1：任意の参照・非対称、eta=0.24 ----
def dF2(p,q):  # Ruzsa distance in F2 between Bern(p),Bern(q)
    return h(p*(1-q)+(1-p)*q)-0.5*h(p)-0.5*h(q)
def tau(p1,p2,q1,q2,eta): return dF2(p1,p2)+eta*(dF2(q1,p1)+dF2(q2,p2))
viol=0; worst=-9
for eta in [1/9,0.24]:
    for _ in range(200000):
        p1,p2,q1,q2=rng.random(4)
        if rng.random()<0.2: q1=rng.choice([0,1,0.5])
        k=dF2(p1,p2)
        if k<1e-10: continue
        t=tau(p1,p2,q1,q2,eta)
        best=min(tau(0,0,q1,q2,eta),tau(0,1,q1,q2,eta),tau(1,0,q1,q2,eta),tau(1,1,q1,q2,eta),tau(.5,.5,q1,q2,eta))
        # 紙の上界 -(1-4eta)k
        worst=max(worst,(best-t)+(1-4*eta)*k)
        if best>=t: viol+=1
say(f"Thm n=1: random 4e5 (eta=1/9,0.24): violations={viol}, max[(best-tau)+(1-4eta)k]={worst:.3e} (paper: <=0)")
# eta>1 反例
eta=1.1
say(f"eta=1.1, ref (delta,U): tau[delta;U]={tau(0,.5,0,.5,eta):.6f}, tau[delta;delta]={tau(0,0,0,.5,eta):.6f}, tau[U;U]={tau(.5,.5,0,.5,eta):.6f}")
# §1.4：M<=4L/13 で k>=(1-2M)M>(5/9)M
Mmax=4*L/13
say(f"§1.4: 4L/13={Mmax:.5f}, 1-2M at max={1-2*Mmax:.5f} vs 5/9={5/9:.5f}")

# ---- 一般の有限可換群 Z/12 で (S_K),(E2_K) の恒等式・データ処理、帰納の連鎖律（位数 2・3 の部分群） ----
N=12
def conv(a,b):
    c=np.zeros(N)
    for i in range(N):
        for j in range(N): c[(i+j)%N]+=a[i]*b[j]
    return c
def neg(a): return np.array([a[(-i)%N] for i in range(N)])
def d(a,b): return H(conv(a,neg(b)))-0.5*H(a)-0.5*H(b)
def unifK(K):
    u=np.zeros(N); u[list(K)]=1/len(K); return u
def push(a,K):  # pi_K
    cos={}
    for i in range(N):
        r=min((i+k)%N for k in K); cos[r]=cos.get(r,0)+a[i]
    return np.array(list(cos.values()))
def dquot(a,b,K):
    # d[pi a; pi b] computed via H(pi(a-b)) etc
    return H(push(conv(a,neg(b)),K))-0.5*H(push(a,K))-0.5*H(push(b,K))
def J(a,K): return H(conv(a,unifK(K)))-H(a)
errS=errE=errInd=0; dpi=9; maxI=0
for K in [{0,6},{0,4,8},{0,3,6,9},{0,2,4,6,8,10}]:
    for _ in range(300):
        m1,m2,n1,n2=[rng.dirichlet(np.ones(N)*rng.choice([0.2,1])) for _ in range(4)]
        k=d(m1,m2); U=unifK(K)
        # 平滑化の競合
        a1,a2=conv(m1,U),conv(m2,U)
        lhs=(d(a1,a2)+(1/9)*(d(n1,a1)+d(n2,a2)))-(k+(1/9)*(d(n1,m1)+d(n2,m2)))
        p10,p20=conv(m1,neg(n1)),conv(m2,neg(n2))
        rhs=dquot(m1,m2,K)-k+(1/9)*sum(J(p,K)-0.5*J(m,K) for p,m in [(p10,m1),(p20,m2)])
        errS=max(errS,abs(lhs-rhs))
        dpi=min(dpi,J(m1,K)-J(p10,K),J(m2,K)-J(p20,K))
        # d[X;U_K]=H(piX)+1/2 log|K|-1/2 H(X)
        errE=max(errE,abs(d(m1,U)-(H(push(m1,K))+0.5*math.log(len(K))-0.5*H(m1))))
        # 連鎖律（帰納の一行）：k = d[pi] + (jbar - j12)
        jb=0.5*(J(m1,K)+J(m2,K)); j12=J(conv(m1,neg(m2)),K)
        errInd=max(errInd,abs(k-(dquot(m1,m2,K)+jb-j12)))
        maxI=min(maxI,jb-j12)
say(f"Z/12, K in orders 2,3,4,6: smoothing-competitor identity err={errS:.2e}; data-processing J_K(p_i0)<=J_K(mu_i) min slack={dpi:.2e}; d[X;U_K] formula err={errE:.2e}; chain rule k=d[pi]+(jbar-j12) err={errInd:.2e}; min(jbar-j12)={maxI:.2e}")
# 帰納の d[X;U_K] - d[pi_a X; U_{K/a}] = 1/2 J_a(X)、Z/12 の K={0,3,6,9}, a=6
K={0,3,6,9}; A={0,6}; err=0
for _ in range(300):
    m=rng.dirichlet(np.ones(N))
    # 商 Z/12 / <6> = Z/6 、K/<6> = {0,3} in Z/6
    q=np.array([m[i]+m[i+6] for i in range(6)])
    def d6(a,b):
        c=np.zeros(6)
        for i in range(6):
            for j in range(6): c[(i-j)%6]+=a[i]*b[j]
        return H(c)-0.5*H(a)-0.5*H(b)
    u6=np.zeros(6); u6[[0,3]]=0.5
    err=max(err,abs(d(m,unifK(K))-d6(q,u6)-0.5*J(m,A)))
say(f"induction step identity in Z/12 (a=6, K=<3>): err={err:.2e}")
