# 試験1: スペクトル欠損 D(mu)=E_p[log(1/w)], w=|mu^|^2, p=w/sum w を Z/N（R の密度の代理）で
import numpy as np, json
N=1<<16
x=np.arange(N); xc=np.minimum(x,N-x).astype(float); xs=np.where(x<N//2,x,x-N).astype(float)
def D(mu):
    mu=mu/mu.sum(); w=np.abs(np.fft.fft(mu))**2
    w=np.clip(w,1e-300,1); p=w/w.sum()
    return float(-(p*np.log(w)).sum()), float(np.log(w.sum())-np.log((w*w).sum()))  # D, d2[X;X]
def H(mu):
    mu=mu/mu.sum(); m=mu[mu>0]; return float(-(m*np.log(m)).sum())
def dist(mu):  # Shannon d[X;X]
    mu=mu/mu.sum(); f=np.fft.fft(mu); s=np.real(np.fft.ifft(f*np.conj(f))); s=np.clip(s,0,None)
    return H(s)-H(mu)
rows=[]
def add(id,mu):
    d,d2=D(mu); h=H(mu); k=dist(mu)
    rows.append(dict(id=id,specdef=d,d2=d2,H=h,k=k,E2_pass=bool(k<=h/9)))
    print(f"{id:34s} D={d:.5f} d2={d2:.5f} H={h:.4f} k={k:.5f} E2={k<=h/9}")
for s in [0.2,0.4,0.6,1,2,6,20,100]:
    add(f"dgauss:sigma={s}",np.exp(-xs**2/(2*s*s)))
for L in [2,3,10,100,1000]:
    add(f"unif:L={L}",(x<L).astype(float))
for L in [100]:
    add(f"triangle:L={L}",np.clip(L-xc,0,None))
    add(f"laplace:b={L}",np.exp(-xc/L))
    add(f"twobump:s={L}",np.exp(-(xs-1000)**2/(2*L*L))+np.exp(-(xs+1000)**2/(2*L*L)))
    add(f"cauchy:g={L}",1/(1+(xs/L)**2))
    add(f"semicircle:L={L}",np.sqrt(np.clip(L*L-xs**2,0,None)))
    add(f"quartic:L={L}",np.exp(-(xs/L)**4))
    add(f"beta(3,3):L={L}",np.clip(1-(xs/L)**2,0,None)**2)
    add(f"beta(9,9):L={L}",np.clip(1-(xs/L)**2,0,None)**8)
# 乱択: 対数凹と混合
rng=np.random.default_rng(0); best=9
for t in range(300):
    c=rng.normal(size=4)*rng.choice([0,1],4); u=xs/200
    V=u**2*np.exp(rng.normal()) + c[0]*u + abs(c[1])*u**4+abs(c[2])*np.abs(u)**3+abs(c[3])*np.abs(u)
    mu=np.exp(-(V-V.min())); mu[np.abs(u)>40]=0
    d,_=D(mu); best=min(best,d)
print("random convex-potential min D:",best); rows.append(dict(id="randlogconcave:n=300",min_specdef=best))
best=9
for t in range(300):
    m=rng.integers(2,6); mu=np.zeros(N)
    for j in range(m):
        mu+=rng.random()*np.exp(-(xs-rng.normal()*300)**2/(2*(50*np.exp(rng.normal()))**2))
    d,_=D(mu); best=min(best,d)
print("random gaussian-mixture min D:",best); rows.append(dict(id="randmix:n=300",min_specdef=best))
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
