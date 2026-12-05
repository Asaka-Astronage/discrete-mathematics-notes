import numpy as np, json, itertools
from fractions import Fraction as Fr
from scipy.optimize import minimize
from energy_lib import *
rows=[]

# (1) brute-force check of fibring identity and I2=logJ on Z/m, 4 independent non-symmetric laws
def brute(m,ps):
    # joint over (x1,x2,x3,x4)
    from collections import defaultdict
    def coll(fn):
        d=defaultdict(float)
        for x in itertools.product(range(m),repeat=4):
            d[fn(x)]+=ps[0][x[0]]*ps[1][x[1]]*ps[2][x[2]]*ps[3][x[3]]
        return sum(v*v for v in d.values())
    H2=lambda fn: -np.log(coll(fn))
    D=lambda x:(x[0]-x[1]+x[2]-x[3])%m; A=lambda x:(x[0]+x[2])%m; B=lambda x:(x[1]+x[3])%m
    T=lambda x:(x[0]-x[1])%m
    I2=(H2(lambda x:(T(x),D(x)))-H2(D))-(H2(lambda x:(T(x),A(x),B(x)))-H2(lambda x:(A(x),B(x))))
    h=lambda i: H2(lambda x:x[i])
    lhs=H2(T)-.5*h(0)-.5*h(1)+H2(lambda x:(x[2]-x[3])%m)-.5*h(2)-.5*h(3)
    dsum=H2(D)-.5*H2(A)-.5*H2(B)
    dfib=(H2(lambda x:(T(x),A(x),B(x)))-H2(lambda x:(A(x),B(x))))-.5*(H2(lambda x:(x[0],A(x)))-H2(A))-.5*(H2(lambda x:(x[1],B(x)))-H2(B))
    return I2,lhs-(dsum+dfib+I2)
for m in (5,7):
    ps=[rng.dirichlet(np.ones(m)) for _ in range(4)]
    I2,res=brute(m,ps)
    F=[FR(p) for p in ps]
    N=np.mean(F[0][0]*F[1][0]*F[2][0]*F[3][0])*np.sum(F[0][1]*F[1][1]*F[2][1]*F[3][1])
    e=lambda i,j: np.sum(F[i][1]*F[j][1])
    form=np.log(N/(e(0,1)*e(2,3)*e(0,2)*e(1,3)))
    print('Z%d brute I2=%.12f formula=%.12f fibring residual=%.2e'%(m,I2,form,res))
    rows.append({'id':f'fibring_check:group=Z{m}','I2_brute':float(I2),'I2_formula':float(form),'identity_residual':float(res)})
# (2) two-point law on Z/m exact
def Jexact(m,supp):
    p=[Fr(0)]*m
    for s in supp: p[s%m]+=Fr(1,len(supp))
    conv=lambda a,b:[sum(a[y]*b[(x-y)%m] for y in range(m)) for x in range(m)]
    rho=conv(p,[p[(-x)%m] for x in range(m)]); rr=conv(rho,rho)
    return sum(x*x for x in rr)*sum(x**4 for x in rho)/sum(x*x for x in rho)**4
for m in range(2,10):
    j=Jexact(m,[0,1]); print('two-point Z/%d J='%m,j,float(j)); rows.append({'id':f'twopoint:m={m}','J':str(j),'J_float':float(j)})
# (3) triangle counterexample on F2^3
shape=(2,2,2); n=8; best=(9,None)
for s in range(40):
    r=minimize(lambda v: d2(sm(v[:n],shape),sm(v[n:2*n],shape))+d2(sm(v[n:2*n],shape),sm(v[2*n:],shape))-d2(sm(v[:n],shape),sm(v[2*n:],shape)), rng.normal(size=3*n)*2,method='L-BFGS-B',options={'maxiter':800})
    if r.fun<best[0]: best=(r.fun,r.x)
P=[sm(best[1][i*n:(i+1)*n],shape) for i in range(3)]
print('tri min slack',best[0]); [print(np.round(p.ravel(),4)) for p in P]
# simple explicit candidates on F2^2: X,Z uniform on distinct lines, Y = mixture
def arr(l): a=np.array(l,float); return (a/a.sum()).reshape(2,2)
for t in (0.5,0.3,0.2,0.1):
    X=arr([1,1,0,0]); Z=arr([1,0,1,0]); Y=arr([1,t,t,0])   # elements order 00,01,10,11
    sl=d2(X,Y)+d2(Y,Z)-d2(X,Z); print('explicit F2^2 t=%.2f slack=%.6f'%(t,sl), d2(X,Y),d2(X,Z))
    rows.append({'id':f'tri_explicit:F2^2,t={t}','slack':float(sl)})
rows.append({'id':'tri_d2_adv:F2^3,starts=40','min_slack':float(best[0]),'X':P[0].ravel().tolist(),'Y':P[1].ravel().tolist(),'Z':P[2].ravel().tolist()})
# also on Z (embedded) triangle adversarial
N=64;m=6
def emb(v): p=np.zeros(N); p[:m]=sm(v,(m,)); return p
w=9
for s in range(20):
    r=minimize(lambda v: d2(emb(v[:m]),emb(v[m:2*m]))+d2(emb(v[m:2*m]),emb(v[2*m:]))-d2(emb(v[:m]),emb(v[2*m:])), rng.normal(size=3*m)*2,method='L-BFGS-B',options={'maxiter':500}); w=min(w,r.fun)
print('tri Z support6 min slack',w); rows.append({'id':'tri_d2_adv:Z,support=6','min_slack':float(w)})
# (4) heat kernel on cube: Bernoulli(q)^n with n*k1=k fixed
def bern_stats(q):
    t=2*q*(1-q); u=1-2*t; x=u*u
    return np.log((1+u)/(1+x)), np.log((1+x*x)*(1+6*x+x*x)/(1+x)**4)
from scipy.optimize import brentq
for n in (1,4,16,64,256,1024):
    q=brentq(lambda q: n*bern_stats(q)[0]-0.1,1e-12,0.17)
    k1,l1=bern_stats(q); print('cube heat n=%d q=%.5f k2=%.4f logJ=%.3e  2k^2/n=%.3e'%(n,q,n*k1,n*l1,2*0.01/n)); rows.append({'id':f'cubeheat:n={n},k2=0.1','q':float(q),'logJ':float(n*l1)})
# (5) Psi fixed point on F2
r=np.roots([1,-3,-1,-1]); r=r[np.isreal(r)].real[0]; p=np.array([r,1])/(r+1)
c=np.array([p[0]**2+p[1]**2,2*p[0]*p[1]])**2; c/=c.sum(); print('Psi fixed F2',p,c, 'k2=',d2(p,p)); rows.append({'id':'Psi_fixed:F2','p0':float(p[0]),'Psi_p0':float(c[0]),'k2':float(d2(p,p))})
# Psi contraction ratio sampling F2^3 and Z gaussian
mx=0
for t in range(20000):
    a=rng.dirichlet(np.ones(8)*rng.choice([0.05,0.3,1,5])).reshape(2,2,2); f,rho=FR(a)
    s=np.fft.ifftn(np.fft.fftn(a)**2).real**2; s/=s.sum()
    if d2(a,a)>1e-6: mx=max(mx,d2(s,s)/d2(a,a))
print('Psi sup ratio F2^3',mx); rows.append({'id':'Psi_ratio:F2^3,n=20000','sup_ratio':float(mx)})
for sg in (3,6):
    p=onZ(gauss(sg)); s=np.fft.ifft(np.fft.fft(p)**2).real**2; s/=s.sum(); print('Psi Z gauss',sg,d2(p,p),d2(s,s)); rows.append({'id':f'Psi_Z:gauss_sigma={sg}','k2':float(d2(p,p)),'k2_after':float(d2(s,s))})
# (7) unbounded triangle failure: X=U_H, Z=U_K, Y=(U_H+U_K)/2 in F2^{2m}
for mm in (1,2,3,4):
    sh=(2,)*(2*mm); X=np.zeros(sh); Z=np.zeros(sh)
    X[(slice(None),)*mm+(0,)*mm]=1; Z[(0,)*mm+(slice(None),)*mm]=1; X/=X.sum(); Z/=Z.sum(); Y=(X+Z)/2
    print('mix tri m=%d d2XY=%.4f d2YZ=%.4f d2XZ=%.4f'%(mm,d2(X,Y),d2(Y,Z),d2(X,Z))); rows.append({'id':f'tri_mix:F2^{2*mm}','d2XY':float(d2(X,Y)),'d2XZ':float(d2(X,Z))})
# (8) biased cube near uniform: f=u^|xi|, n=k/u ; E2_2 check
for u in (0.05,0.01,0.002):
    n=int(round(0.3/u)); k1=np.log((1+u)/(1+u*u)); x=u*u; l1=np.log((1+x*x)*(1+6*x+x*x)/(1+x)**4); H2=-n*np.log((1+u)/2)
    print('biased cube u=%g n=%d k2=%.4f logJ=%.3e H2=%.1f E2_2=%s'%(u,n,n*k1,n*l1,H2,n*k1<=H2/9)); rows.append({'id':f'biascube:u={u},n={n}','k2':float(n*k1),'logJ':float(n*l1),'H2':float(H2),'E2_H2_pass':bool(n*k1<=H2/9)})
# (9) gaussian pair J vs 2*d_R
for s1,s2 in [(6,9),(5,20)]:
    p,q=onZ(gauss(s1,200)),onZ(gauss(s2,200)); print('gauss pair',s1,s2,np.log(J(p,q)),np.log((s1*s1+s2*s2)/(2*s1*s2))); rows.append({'id':f'Jgauss:sigma=({s1},{s2})','logJ':float(np.log(J(p,q))),'two_dR':float(np.log((s1*s1+s2*s2)/(2*s1*s2)))})
# (10) R2 matching configuration N'=X2+X2~ : expect 1/2 log 2
N=4096; r=FR(onZ(gauss(6)))[1]; rn=FR(onZ(np.convolve(gauss(6),gauss(6))))[1]; a=np.r_[0:N//4,-N//4:0]
v=np.sum(r[a]*r[a]*rn[(2*a)%N])/(rn[0]*np.sum(r[a]*r[a])); print('R2 matching',-np.log(v),0.5*np.log(2)); rows.append({'id':'R2:gauss_sigma=6,Nprime=X2+X2copy','R2':float(-np.log(v)),'half_log2':float(0.5*np.log(2))})
# (6) R2 brute force check on Z small supports (embed Z/61)
m=61; Y=np.zeros(m);Z=np.zeros(m);Np=np.zeros(m); Y[:4]=rng.dirichlet(np.ones(4)); Z[:3]=rng.dirichlet(np.ones(3)); Np[:5]=rng.dirichlet(np.ones(5))
from collections import defaultdict
def H2j(fn):
    d=defaultdict(float)
    for y in range(4):
        for z in range(3):
            for w in range(5): d[fn(y,z,w)]+=Y[y]*Z[z]*Np[w]
    return -np.log(sum(v*v for v in d.values()))
R2b=H2j(lambda y,z,w:(y-z,y+z+w))-H2j(lambda y,z,w:(y+z,y+z+w))
rY,rZ,rN=FR(Y)[1],FR(Z)[1],FR(Np)[1]; a=np.arange(-8,9)
R2f=-np.log(np.sum(rY[a%m]*rZ[a%m]*rN[(2*a)%m])/(rN[0]*np.sum(rY[a%m]*rZ[a%m])))
print('R2 brute',R2b,'formula',R2f); rows.append({'id':'R2_check:Z,supports=(4,3,5)','brute':float(R2b),'formula':float(R2f)})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
