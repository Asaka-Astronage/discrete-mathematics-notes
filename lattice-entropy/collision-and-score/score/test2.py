import numpy as np, json, sys

from score_lib import *
rng=np.random.default_rng(7)
rows=[]
def KL(a,b):
    s=a>0; return float((a[s]*np.log(a[s]/b[s])).sum())
# (1) exact decrement identity, sequential update of mu1 only
def upd1(g,m1,m2,n1,eta):
    P=g.pot(g.diff(m1,m2),m2,1)+(eta*g.pot(g.diff(m1,n1),n1,1) if eta>0 else 0)
    e=-(2/(1+eta))*P; ok=np.isfinite(e); t=np.zeros_like(m1); t[ok]=np.exp(e[ok]-e[ok].max()); return t/t.sum()
worst=0
for name,g in (("F2^3",f2(3)),("Z/7",cyc(7)),("Z/12",cyc(12)),("Zwin",cyc(64))):
    for tr in range(20):
        if name=="Zwin":
            S=list(range(20,31)); m1,m2,n1=rnd(rng, 64,S),rnd(rng, 64,S),rnd(rng, 64,S)
        else: m1,m2,n1=rnd(rng, g.N),rnd(rng, g.N),rnd(rng, g.N)
        for eta in (0.0,1/9,0.5):
            a=upd1(g,m1,m2,n1,eta)
            T=lambda u: g.d(u,m2)+eta*g.d(u,n1)
            lhs=T(m1)-T(a)
            rhs=0.5*(1+eta)*KL(m1,a)+KL(g.diff(a,m2),g.diff(m1,m2))+eta*KL(g.diff(a,n1),g.diff(m1,n1))
            worst=max(worst,abs(lhs-rhs))
            # general identity with random rho << mu1
            rho=rnd(rng, g.N,list(np.nonzero(m1>0)[0]))
            lhs2=T(rho)-T(m1)
            rhs2=0.5*(1+eta)*(KL(rho,a)-KL(m1,a))-KL(g.diff(rho,m2),g.diff(m1,m2))-eta*KL(g.diff(rho,n1),g.diff(m1,n1))
            worst=max(worst,abs(lhs2-rhs2))
rows.append(dict(id="identity:decrement_and_firstvariation,runs=240",max_abs_err=worst)); print(rows[-1])
# (2) maximal correlation rho_m(X_i ; X1-X2)^2
def maxcorr2(g,m1,m2,side):
    p12=g.diff(m1,m2); N=g.N; J=np.zeros((N,N))
    for x in np.nonzero(m1>0)[0]:
        for y in np.nonzero(m2>0)[0]:
            s=g.sub[x,y]; J[(x if side==1 else y),s]+=m1[x]*m2[y]
    m=m1 if side==1 else m2
    r=np.nonzero(m>0)[0]; c=np.nonzero(p12>0)[0]
    Q=J[np.ix_(r,c)]/np.sqrt(np.outer(m[r],p12[c])); sv=np.linalg.svd(Q,compute_uv=False)
    return float(sv[1]**2) if len(sv)>1 else 0.0
g=cyc(64); mn=9;
for tr in range(300):
    w=int(rng.integers(2,12)); S=list(range(20,20+w)); a,b=rnd(rng, 64,S),rnd(rng, 64,list(range(20,20+int(rng.integers(2,12)))))
    mn=min(mn,maxcorr2(g,a,b,1)+maxcorr2(g,a,b,2))
rows.append(dict(id="maxcorr_sum:Z_random_pairs,runs=300",min_sum=mn)); print(rows[-1])
g3=f2(4); mn=9; mx=0
for tr in range(300):
    a,b=rnd(rng, 16),rnd(rng, 16); s=maxcorr2(g3,a,b,1)+maxcorr2(g3,a,b,2); mn=min(mn,s); mx=max(mx,s)
rows.append(dict(id="maxcorr_sum:F2^4_random_pairs,runs=300",min_sum=mn,max_sum=mx)); print(rows[-1])
# at fixed points
g=cyc(512); c=256
for L in (60,200):
    u=unif(512,[c+i for i in range(L)]); r=run(g,u.copy(),u.copy(),1/9,iters=3000)
    r1=maxcorr2(g,r['m1'],r['m2'],1); r2=maxcorr2(g,r['m1'],r['m2'],2)
    taupt=(1/9)*np.log(L)
    rows.append(dict(id=f"Z_fixedpoint_unif[0,{L}):eta=0.111",k=r['k'],H1=r['H1'],tau=r['tau'],tau_pointmass_pair=float(taupt),E2_pass=bool(r['k']<=(1/9)*r['H1']),beats_pointmass=bool(r['tau']<taupt),maxcorr2_1=r1,maxcorr2_2=r2,trav1=r['trav1'],its=r['its'])); print(rows[-1])
# (3) other finite groups: does the flow always reach k=0?
for N in (5,8,9,12,15,16,21):
    g=cyc(N); ks=[]; inc=0
    for tr in range(8):
        for eta in (0.0,1/9):
            r=run(g,rnd(rng, N),rnd(rng, N),eta,iters=20000); ks.append(r['k']); inc=max(inc,r['maxinc_undamped'])
    rows.append(dict(id=f"Z/{N}_rand_noniid:runs=16",max_final_k=max(ks),maxinc_undamped=inc)); print(rows[-1])
# cyclic, structured start (interval in Z/N): metastable?
for N,L in ((31,6),(64,8),(101,10)):
    g=cyc(N); u=unif(N,list(range(L)))
    for eta in (0.0,1/9):
        for iters in (200,5000):
            r=run(g,u.copy(),u.copy(),eta,iters=iters)
            rows.append(dict(id=f"Z/{N}_unif[0,{L}):eta={eta:.3f},iters={iters}",k=r['k'],H1=r['H1'],its=r['its'],trav1=r['trav1'],k0=r['k0'])); print(rows[-1])
# F2^n structured: interval-like / Hamming ball starts with eta
for n in (5,6,7):
    g=f2(n); ball=[0]+[1<<i for i in range(n)]; u=unif(g.N,ball)
    for eta in (0.0,1/9):
        r=run(g,u.copy(),u.copy(),eta,iters=5000)
        rows.append(dict(id=f"F2^{n}_hammingball1:eta={eta:.3f}",k0=r['k0'],k=r['k'],H1=r['H1'],trav1=r['trav1'],its=r['its'],maxinc=r['maxinc_undamped'])); print(rows[-1])
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
