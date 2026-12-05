"""Independent parity-conditioned entropy calculations."""
import numpy as np, math
from collections import defaultdict
def H(v):
    v=np.array([x for x in v if x>0]); return float(-(v*np.log(v)).sum())
def dg(s):
    R=int(8*s+3); xs=np.arange(-R,R+1); w=np.exp(-xs**2/(2*s*s)); w/=w.sum(); return dict(zip(xs.tolist(),w.tolist()))
def delta2(p):
    J=defaultdict(float)
    for a,pa in p.items():
        for b,pb in p.items(): J[(a+b,a-b)]+=pa*pb
    def m(f):
        d=defaultdict(float)
        for k,w in J.items(): d[f(k)]+=w
        return H(d.values())
    # I(S:D|S mod 2) = H(S,par)+H(D,par)−H(S,D,par)−H(par)；par は S で決まる
    return m(lambda k:k[0]) + m(lambda k:(k[1],k[0]%2)) - m(lambda k:k) - m(lambda k:k[0]%2)
for s in [1.5,3.0]: print("dgauss",s,"delta2",delta2(dg(s)))
print("unif{0..9} delta2",delta2({i:0.1 for i in range(10)}))
u=np.ones(10)/10; s3=np.convolve(np.convolve(u,u),u); print("unif{0..9} 4D3",4*(H(s3)-H(u)))
