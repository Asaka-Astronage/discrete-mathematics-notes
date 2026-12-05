from energy_lib import *
# T_A : (U2) J>=1 ?
for name,shape in [('F2^1',(2,)),('F2^2',(2,2)),('F2^3',(2,2,2)),('F2^4',(2,2,2,2)),('Z3',(3,)),('Z4',(4,)),('Z5',(5,)),('Z7',(7,)),('F3^2',(3,3)),('Z2xZ4',(2,4)),('Z8',(8,))]:
    for iid in (True,False):
        b,x=minJ(shape,iid,starts=30 if np.prod(shape)<=9 else 12)
        rows.append({'id':f'U2minJ:group={name},iid={int(iid)}','minJ':float(b)})
        print(name,iid,'min J=%.10f'%b,flush=True)
# random sampling F2^n : count violations
for name,shape in [('F2^3',(2,2,2)),('F2^5',(2,)*5)]:
    m=9;
    for t in range(20000):
        a=rng.dirichlet(np.ones(int(np.prod(shape)))*rng.choice([0.05,0.3,1,5])).reshape(shape)
        b=rng.dirichlet(np.ones(int(np.prod(shape)))*rng.choice([0.05,0.3,1,5])).reshape(shape)
        m=min(m,J(a,b))
    rows.append({'id':f'U2rand:group={name},n=20000','minJ':float(m)}); print('rand',name,m,flush=True)
# Z examples (embed in Z/N)
ex={'bern':[1,1],'unif3':[1,1,1],'unif10':[1]*10,'unif100':[1]*100}
for s in (0.5,1,2,6,8,12): ex[f'dgauss_s{s}']=gauss(s)
x=np.arange(-100,101)
ex['g8_cos3_e0.3']=np.exp(-x**2/128.)*(1+0.3*np.cos(2*np.pi*x/3))
ex['g8_parity_e0.3']=np.exp(-x**2/128.)*(1+0.3*(-1.0)**x)
ex['g8+2g8shift40']=np.exp(-x**2/128.)+np.exp(-(x-40)**2/128.)
ex['g8_skew']=np.exp(-x**2/128.)*(1+0.5*np.tanh(x/8.))
ex['2G6+bern']=np.convolve(np.repeat(gauss(6),1)[...,None].repeat(2,1).ravel()*np.tile([1,0],len(gauss(6))),[1,1])
for k,w in ex.items():
    p=onZ(w); j=J(p,p); kk=kS(p,p); H=shan(p); f,_=FR(p)
    k2=-np.log(np.mean(f*f)/np.mean(f)); H2=-np.log(np.mean(f))
    rows.append({'id':f'ZJ:dist={k}','J':float(j),'logJ':float(np.log(j)),'k_shannon':float(kk),'H':float(H),'E2_pass_eta1/9':bool(kk<=H/9),'k2':float(k2),'H2':float(H2),'E2_H2_pass':bool(k2<=H2/9)})
    print(k,'J=%.8f logJ=%.3e kS=%.4f H=%.4f E2=%s k2=%.4f H2=%.4f E2_2=%s'%(j,np.log(j),kk,H,kk<=H/9,k2,H2,k2<=H2/9),flush=True)
# non-iid Z pair, gauss widths
for s1,s2 in [(6,6.5),(6,12),(8,24)]:
    p,q=onZ(gauss(s1,150)),onZ(gauss(s2,150)); j=J(p,q); kk=kS(p,q); Hm=0.5*(shan(p)+shan(q))
    rows.append({'id':f'ZJpair:sigma=({s1},{s2})','J':float(j),'k_shannon':float(kk),'E2_pass':bool(kk<=Hm/9)}); print('pair',s1,s2,j,kk,kk<=Hm/9)
# T_B triangle for d2
worst=9
for shape in [(2,2,2),(5,),(8,),(3,3),(12,)]:
    n=int(np.prod(shape)); w=9
    for t in range(20000):
        P=[rng.dirichlet(np.ones(n)*rng.choice([0.05,0.3,1,5])).reshape(shape) for _ in range(3)]
        w=min(w,d2(P[0],P[1])+d2(P[1],P[2])-d2(P[0],P[2]))
    rows.append({'id':f'tri_d2:shape={shape},n=20000','min_slack':float(w)}); print('tri',shape,w,flush=True)
# T_R: R2 gaussian = 1/2 log 3
def rho_of(w,N=4096): return FR(onZ(w,N))[1]
N=4096
for s in (4,8):
    r=rho_of(gauss(s),N); idx=np.arange(N); r2=r[(2*idx)%N]
    # rho_N(2a): a in Z embedded mod N; valid since support small
    a=np.r_[0:N//4, -N//4:0]
    val=np.sum(r[a]*r[a]*r[(2*a)%N])/(r[0]*np.sum(r[a]*r[a]))
    rows.append({'id':f'R2:gauss_sigma={s}','R2':float(-np.log(val)),'half_log3':float(0.5*np.log(3))}); print('R2',s,-np.log(val),0.5*np.log(3))
# T_C: sup of int f^2/int f over densities on R (piecewise const cells, upsample r)
def ratio(v,m=30,r=8):
    w=sm(v,(m,)); P=np.repeat(w,r)/r; c=np.convolve(P,P[::-1]); return -(np.sum(np.convolve(c,c[::-1])[len(c)-1:len(c)]) )/np.sum(c[len(c)//2:len(c)//2+1]) if False else -np.sum(np.convolve(P,P)**2)/np.sum(P**2)
best=0
for s in range(6):
    v0=-(np.arange(30)-14.5)**2/(2*rng.uniform(2,6)**2)+rng.normal(size=30)*0.1
    r=minimize(ratio,v0,method='L-BFGS-B',options={'maxiter':400}); best=min(best,r.fun)
    if r.fun==best: wbest=sm(r.x,(30,))
g=-ratio(-(np.arange(30)-14.5)**2/(2*4.0**2))
rows.append({'id':'supdoubling2:cells=30,up=8','best_ratio':float(-best),'gauss_ratio_same_grid':float(g),'cont_gauss':2**-0.5,'young_upper':0.7698})
print('sup ratio',-best,'gauss',g, np.round(wbest,4))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
