"""Independent Bernoulli and Hamming-ball checks and collision-energy controls."""
import numpy as np, itertools, json
from fractions import Fraction as Fr
L=np.log
def H(p): p=np.asarray(p,float); p=p[p>0]; return -np.sum(p*L(p))
def h(q): return H([q,1-q])
# --- T: F2, tau = d[X1;X2] + eta*(d[X0;X1]+d[X0;X2]), X_i=Bern(p_i), X0=Bern(r)
def dF2(a,b): s=a*(1-b)+b*(1-a); return h(s)-.5*h(a)-.5*h(b)
def tau(p1,p2,r,eta): return dF2(p1,p2)+eta*(dF2(r,p1)+dF2(r,p2))
out={}
for r in (0.1,0.03):
  for eta in (0.99,1.5,2.0,3.0):
    g=np.concatenate([np.linspace(0,0.02,4001),np.linspace(0.02,1,2001)])
    # symmetric optimum first, then 2D check on a coarser grid
    t1=np.array([tau(p,p,r,eta) for p in g]); i=t1.argmin()
    G=np.linspace(0,0.06,301); T2=np.array([[tau(a,b,r,eta) for b in G] for a in G]); j=np.unravel_index(T2.argmin(),T2.shape)
    out[f"r={r},eta={eta}"]=dict(p_sym=g[i],tau_sym=t1[i],k_sym=dF2(g[i],g[i]),tau_2d=T2[j],p_2d=(G[j[0]],G[j[1]]),tau_pm=tau(0,0,r,eta),tau_unif=tau(.5,.5,r,eta))
for k,v in out.items(): print('T',k,{a:(round(b,7) if isinstance(b,float) else b) for a,b in v.items()})
# Hamming ball {0,e1..en} uniform: k=d[X;X]=H(X-X')-H(X)
for n in (5,6,7):
  pts=[tuple(0 for _ in range(n))]+[tuple(int(i==j) for i in range(n)) for j in range(n)]
  from collections import Counter
  c=Counter(tuple((a+b)%2 for a,b in zip(x,y)) for x in pts for y in pts)
  print('Hamming n=%d k=%.10f'%(n,H(np.array(list(c.values()))/len(pts)**2)-L(n+1)))
# --- E: two-point J via float FFT, rho = autocorrelation
for m in range(2,10):
  p=np.zeros(m); p[0]+=.5; p[1%m]+=.5
  P=np.fft.fft(p); rho=np.fft.ifft(P*np.conj(P)).real; rr=np.fft.ifft(np.fft.fft(rho)**2).real
  J=np.sum(rr**2)*np.sum(rho**4)/np.sum(rho**2)**4
  print('E twopoint m=%d J=%.12f'%(m,J), 'vs 35/36=%.12f 43/36=%.12f'%(35/36,43/36))
# d2 = H2(X-Y)-H2(X)/2-H2(Y)/2 on F2^2 (elements 00,01,10,11 ~ ints 0..3, xor)
H2=lambda p: -L(np.sum(np.asarray(p)**2))
def d2(x,y):
  s=np.zeros(4)
  for a in range(4):
    for b in range(4): s[a^b]+=x[a]*y[b]
  return H2(s)-.5*H2(x)-.5*H2(y)
for t in (0.5,0.3,0.2,0.1):
  X=np.array([1,1,0,0])/2; Z=np.array([1,0,1,0])/2; Y=np.array([1,t,t,0])/(1+2*t)
  print('E tri F2^2 t=%.1f slack=%.12f'%(t,d2(X,Y)+d2(Y,Z)-d2(X,Z)))
