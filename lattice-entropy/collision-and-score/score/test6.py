import numpy as np, json, sys

from score_lib import *
rng=np.random.default_rng(3); rows=[]; h=0.5*np.log(2)
def out(d): rows.append(d); print(d); sys.stdout.flush()
# (a) Stam inequality for the ratio score  I_a(mu)=sum mu(x+a)^2/mu(x) - 1  (any abelian group)
def Ia(g,m,a):  # shift by group element a: mu(x+a) -> index y with sub[y,x]=a
    idx=np.array([int(np.nonzero(g.sub[:,x]==a)[0][0]) for x in range(g.N)]); return float((m[idx]**2/m).sum()-1)
def conv_sum(g,a,b):  # law of A+B = A-(-B)
    neg=np.array([int(np.nonzero(g.sub[0,:]==x)[0][0]) for x in range(g.N)])  # sub[0,y]=x  => y=-x
    bm=np.zeros(g.N); bm[neg]=b; return g.diff(a,bm)
for name,g in (("F2^4",f2(4)),("Z/9",cyc(9)),("Z/12",cyc(12))):
    worst=9; worst_iid=0
    for tr in range(200):
        a=int(rng.integers(1,g.N)); m1=rnd(rng, g.N); m2=rnd(rng, g.N)
        i1,i2,i12=Ia(g,m1,a),Ia(g,m2,a),Ia(g,conv_sum(g,m1,m2),a)
        worst=min(worst,(1/i12)/((1/i1)+(1/i2)))
        worst_iid=max(worst_iid,Ia(g,conv_sum(g,m1,m1),a)/Ia(g,m1,a))
    out(dict(id=f"stam_ratio_score:{name},runs=200",min_ratio_lhs_over_rhs=worst,max_Ia_S2_over_Ia_X_iid=worst_iid))
# (b) self-convolution (CLT) flow on F2^10: A = H (dim 5) + K random points
def fwht(a):
    a=a.copy(); n=len(a); hh=1
    while hh<n:
        for i in range(0,n,hh*2):
            x=a[i:i+hh].copy(); y=a[i+hh:i+2*hh].copy(); a[i:i+hh]=x+y; a[i+hh:i+2*hh]=x-y
        hh*=2
    return a
n=12; N=2**n
for K in (8,16,32):
    S=set(range(32))
    while len(S)<32+K: S.add(int(rng.integers(32,N)))
    m=np.zeros(N); m[list(S)]=1/len(S); f=fwht(m)
    Hm={mm:H(np.clip(fwht(f**mm)/N,0,None)) for mm in (1,2,4,8,16,32,64)}
    k0=Hm[2]-Hm[1]
    out(dict(id=f"selfconv_flow:F2^12_H5+{K}pts",k0=k0,**{f"trav_m={mm}_over_k0":(Hm[2*mm] - 0.5*Hm[mm]-0.5*Hm[mm] if False else (H(np.clip(fwht(f**(mm+1))/N,0,None))-0.5*Hm[1]-0.5*Hm[mm])/k0) for mm in (2,4,8,16,32)},**{f"d_m={mm}":Hm[2*mm]-Hm[mm] for mm in (1,2,4,8,16,32)}))
# (c) cube heat flow (noise operator) is not monotone for k: start at coset uniform (k=0)
g=f2(4); Hs=unif(16,[0,3,12,15])
for rho in (0.9,0.5):
    p=(1-rho)/2; nz=np.array([p**bin(x).count('1')*(1-p)**(4-bin(x).count('1')) for x in range(16)])
    m=conv_sum(g,Hs,nz); out(dict(id=f"noise_operator:F2^4_cosetuniform,rho={rho}",k_before=g.d(Hs,Hs),k_after=g.d(m,m)))
# (d) more Z fixed points: quantization k ~ (1/2 log 2) * (# eigenvalues 1/2)
def spec(g,m1,m2,top=6):
    p12=g.diff(m1,m2); N=g.N; J=np.zeros((N,N))
    for x in np.nonzero(m1>0)[0]:
        for y in np.nonzero(m2>0)[0]: J[x,g.sub[x,y]]+=m1[x]*m2[y]
    r=np.nonzero(m1>1e-300)[0]; c=np.nonzero(p12>1e-300)[0]
    Q=J[np.ix_(r,c)]/np.sqrt(np.outer(m1[r],p12[c])); sv=np.linalg.svd(Q,compute_uv=False); return [round(float(v*v),4) for v in sv[1:top+1]]
N=1024; g=cyc(N); c=N//2; eta=1/9
for name,S in (("interval30+{0,300}",[c-200+i+j for i in range(30) for j in (0,300)]),
               ("gap6x40_step100",[c-450+i+100*j for i in range(40) for j in range(6)]),
               ("interval+3far",[c-200+i for i in range(40)]+[c+100,c+177,c+260])):
    u=unif(N,S); r=run(g,u.copy(),u.copy(),eta,iters=3000); sp=spec(g,r['m1'],r['m2'])
    out(dict(id=f"Z_{name}:eta=0.111",k0=r['k0'],k=r['k'],k_over_halflog2=r['k']/h,H1=r['H1'],E2_pass=bool(r['k']<=eta*r['H1']),its=r['its'],trav1=r['trav1'],maxinc=r['maxinc_undamped'],spec=sp,n_eig_ge_0p45=int(sum(v>=0.45 for v in sp)),supp=int((r['m1']>1e-12).sum())))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
