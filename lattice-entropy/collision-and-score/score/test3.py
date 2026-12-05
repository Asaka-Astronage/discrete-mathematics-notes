import numpy as np, json, sys

from score_lib import *
rng=np.random.default_rng(11)
rows=[]
def spec(g,m1,m2,side=1,top=8):
    p12=g.diff(m1,m2); N=g.N; J=np.zeros((N,N))
    for x in np.nonzero(m1>0)[0]:
        for y in np.nonzero(m2>0)[0]:
            J[(x if side==1 else y),g.sub[x,y]]+=m1[x]*m2[y]
    m=m1 if side==1 else m2; r=np.nonzero(m>1e-300)[0]; c=np.nonzero(p12>1e-300)[0]
    Q=J[np.ix_(r,c)]/np.sqrt(np.outer(m[r],p12[c])); sv=np.linalg.svd(Q,compute_uv=False)
    return [float(v*v) for v in sv[1:top+1]]
h=0.5*np.log(2)
def add(id,g,r,eta):
    sp=spec(g,r['m1'],r['m2'])
    d=dict(id=id,k0=r['k0'],k=r['k'],k_over_halflog2=r['k']/h,H1=r['H1'],H2=r['H2'],E2_pass=bool(r['k']<=eta*0.5*(r['H1']+r['H2'])+1e-12),
           trav1=r['trav1'],trav2=r['trav2'],its=r['its'],maxinc=r['maxinc_undamped'],spec_T1sq=[round(v,5) for v in sp],n_eig_ge_0p45=int(sum(v>=0.45 for v in sp)))
    rows.append(d); print(d); sys.stdout.flush()
eta=1/9
# Z, 1-dim
N=1024; g=cyc(N); c=N//2
u=unif(N,[c+i for i in range(200)]); add("Z_unif[0,200):eta=0.111",g,run(g,u.copy(),u.copy(),eta),eta)
# Z, "2-dim" box embedded: x+60*y, x,y in [0,8)
S=[c-250+x+60*y for x in range(8) for y in range(8)]
u=unif(N,S); add("Z_box8x8_step60:eta=0.111",g,run(g,u.copy(),u.copy(),eta,iters=3000),eta)
# Z, "3-dim" cube-like {0..3}+20{0..3}+110{0..3}
S=[c-250+x+20*y+110*z for x in range(4) for y in range(4) for z in range(4)]
u=unif(N,S); add("Z_box4x4x4:eta=0.111",g,run(g,u.copy(),u.copy(),eta,iters=3000),eta)
# Z non-iid: interval vs gaussian
S1=[c+i for i in range(150)]; x=np.arange(-60,61); ga=np.zeros(N); ga[c+x]=np.exp(-x**2/(2*15.0**2)); ga/=ga.sum()
add("Z_unif150_vs_gauss15:eta=0.111",g,run(g,unif(N,S1),ga,eta,iters=3000),eta)
# F2^n: perturbed unstable fixed points
for n in (5,6,7):
    g2=f2(n); ball=[0]+[1<<i for i in range(n)]
    u=unif(g2.N,ball); pert=u*np.exp(0.05*rng.standard_normal(g2.N)); pert/=pert.sum()
    r0=dict(m1=u,m2=u,k0=g2.d(u,u),k=g2.d(u,u),H1=H(u),H2=H(u),trav1=g2.d(u,u),trav2=g2.d(u,u),its=0,maxinc_undamped=0.0)
    add(f"F2^{n}_hammingball1_exact_fixedpoint:eta=0.111",g2,r0,eta)
    for e in (0.0,eta):
        add(f"F2^{n}_hammingball1_perturbed5pct:eta={e:.3f}",g2,run(g2,pert.copy(),pert.copy(),e,iters=5000),e)
# F2^n non-iid sets
for n,a,b in ((6,10,14),(7,12,20),(7,24,24)):
    g2=f2(n)
    for tr in range(2):
        A=unif(g2.N,rng.choice(g2.N,a,replace=False)); B=unif(g2.N,rng.choice(g2.N,b,replace=False))
        add(f"F2^{n}_randsets_{a}_vs_{b}:eta=0.111,trial={tr}",g2,run(g2,A,B,eta,iters=5000),eta)
# F2^n: subgroup + noise mixture (PFR-like) noniid
g2=f2(7)
for tr in range(3):
    Hs=unif(128,range(16)); A=0.7*Hs+0.3*rnd(rng, 128); B=0.6*unif(128,[x^37 for x in range(16)])+0.4*rnd(rng, 128)
    add(f"F2^7_cosetmix_noniid:eta=0.111,trial={tr}",g2,run(g2,A,B,eta,iters=5000),eta)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
