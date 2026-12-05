from score_lib import *
mode=sys.argv[1]
if mode=='f2':
    for n in (3,4,5):
        g=f2(n)
        for tr in range(6):
            m1=rnd(rng, g.N); m2=rnd(rng, g.N)
            for eta in (0.0,1/9):
                r=run(g,m1,m2,eta); rec(f"F2^{n}_rand_noniid:eta={eta:.3f},trial={tr}",r,dict(coset1=iscoset(g,r['m1']),supp1=int((r['m1']>1e-12).sum())))
            r=run(g,m1,m1.copy(),0.0); rec(f"F2^{n}_rand_iid:eta=0,trial={tr}",r,dict(coset1=iscoset(g,r['m1']),supp1=int((r['m1']>1e-12).sum())))
    # structured: subgroup + extra points
    for n,hd,extra in ((5,3,2),(6,3,3),(6,4,4),(7,4,6)):
        g=f2(n); S=set(range(2**hd))
        while len(S)<2**hd+extra: S.add(int(rng.integers(2**hd,g.N)))
        m=unif(g.N,S)
        for eta in (0.0,1/9):
            r=run(g,m,m.copy(),eta); rec(f"F2^{n}_H{hd}+{extra}pts:eta={eta:.3f}",r,dict(coset1=iscoset(g,r['m1']),supp1=int((r['m1']>1e-12).sum())))
    # random set uniform
    for n,sz in ((5,6),(6,8),(6,12)):
        g=f2(n); S=rng.choice(g.N,sz,replace=False); m=unif(g.N,S)
        for eta in (0.0,1/9):
            r=run(g,m,m.copy(),eta); rec(f"F2^{n}_randset{sz}:eta={eta:.3f}",r,dict(coset1=iscoset(g,r['m1']),supp1=int((r['m1']>1e-12).sum())))
if mode=='z':
    N=512; g=cyc(N); c=N//2
    def gauss(sig,R,mu=0.0):
        p=np.zeros(N); x=np.arange(-R,R+1); p[c+x]=np.exp(-(x-mu)**2/(2*sig*sig)); return p/p.sum()
    def var(m):
        x=np.arange(N)-c; mu=(m*x).sum(); return float((m*(x-mu)**2).sum())
    def klg(m):
        v=var(m)
        if v <= 0:
            return None
        x=np.arange(N)-c; mu=(m*x).sum()
        q=np.exp(-(x-mu)**2/(2*v)); q/=q.sum(); s=m>0
        if not np.all(q[s] > 0):
            return None
        return float((m[s]*np.log(m[s]/q[s])).sum())
    starts={}
    for L in (3,8,20,60): starts[f"unif[0,{L})"]=(unif(N,[c+i for i in range(L)]),)*2
    for sig in (1.0,2.0,5.0): starts[f"gauss_sig={sig}"]=(gauss(sig,int(8*sig)+2),)*2
    starts["gauss_2_vs_6"]=(gauss(2.0,60),gauss(6.0,60))
    starts["gauss_3_vs_unif40"]=(gauss(3.0,30),unif(N,[c+i-20 for i in range(40)]))
    for tr in range(3):
        S=[c+i for i in range(-15,16)]; starts[f"rand31_noniid:trial={tr}"]=(rnd(rng, N,S),rnd(rng, N,S))
    starts["twopt_0_7"]=(unif(N,[c,c+7]),)*2
    starts["sparse{0,1,10,11}"]=(unif(N,[c,c+1,c+10,c+11]),)*2
    starts["interval+far"]=(unif(N,[c+i for i in range(20)]+[c+60]),)*2
    for name,(a,b) in starts.items():
        for eta in (0.0,1/9):
            r=run(g,a.copy(),b.copy(),eta,iters=1500)
            k=r['k']; E2=bool(k<=eta*0.5*(r['H1']+r['H2'])+1e-12)
            rec(f"Z_{name}:eta={eta:.3f}",r,dict(var1_0=var(a),var1=var(r['m1']),var2=var(r['m2']),KLtoGauss1=klg(r['m1']),supp1=int((r['m1']>1e-12).sum()),E2_pass=E2,k_over_halflog2=k/(0.5*np.log(2))))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
