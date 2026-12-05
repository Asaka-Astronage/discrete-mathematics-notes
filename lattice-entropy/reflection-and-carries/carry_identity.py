"""Enumerate the three conditional mutual informations for m=3."""
import numpy as np, itertools, math
from collections import defaultdict
rng=np.random.default_rng(7)
def H(d):
    v=np.array([x for x in d.values() if x>0]); return float(-(v*np.log(v)).sum())
def marg(J,f):
    o=defaultdict(float)
    for k,v in J.items(): o[f(k)]+=v
    return o
def run(m, pmfs):
    cells=[(i,j) for i in range(m) for j in range(m)]
    sup=[list(p.items()) for p in pmfs]
    J=defaultdict(float)   # key: (W,Z1,Z2,Z3,C)
    for combo in itertools.product(*[sup[i] for (i,j) in cells]):
        ys=[c[0] for c in combo]; pr=np.prod([c[1] for c in combo])
        W=sum(ys); Z1=sum(i*y for (i,j),y in zip(cells,ys)); Z2=sum(j*y for (i,j),y in zip(cells,ys))
        Z3=sum(((-i-j)%m)*y for (i,j),y in zip(cells,ys)); C=sum(math.ceil((i+j)/m)*y for (i,j),y in zip(cells,ys))
        assert Z1+Z2+Z3==m*C
        J[(W,Z1,Z2,Z3)]+=pr
    h=lambda f:H(marg(J,f))
    HW=h(lambda k:k[0])
    c=lambda f:h(lambda k:(k[0],)+f(k))-HW
    H1=c(lambda k:(k[1],));H2=c(lambda k:(k[2],));H3=c(lambda k:(k[3],))
    H12=c(lambda k:(k[1],k[2]));H13=c(lambda k:(k[1],k[3]));H23=c(lambda k:(k[2],k[3]))
    H123=c(lambda k:(k[1],k[2],k[3])); HS=c(lambda k:(k[1]+k[2],))
    I12=H1+H2-H12;I13=H1+H3-H13;I23=H2+H3-H23; d=I12+I13+I23
    bsg=3*I12+2*HS-H1-H2
    drift=2*(HS-H3)+2*(H123-H12)-(H123-H13)-(H123-H23)
    # 分布の一致 (W,Z1,Z2) vs (W,Z1,Z3)
    A=marg(J,lambda k:(k[0],k[1],k[2])); B=marg(J,lambda k:(k[0],k[1],k[3]))
    sym=max(abs(A.get(x,0)-B.get(x,0)) for x in set(A)|set(B))
    A2=marg(J,lambda k:(k[0],k[2],k[3]))
    sym23=max(abs(A.get(x,0)-A2.get(x,0)) for x in set(A)|set(A2))
    assert abs(bsg - d - drift) < 1e-12 and sym < 1e-12
    return dict(I12=I12,I13=I13,I23=I23,delta=d,bsg_minus_delta_minus_drift=bsg-d-drift,
                drift=drift,two_term=2*(HS-H3),H2_minus_H3=H2-H3,sym_12_13=sym,sym_12_23=sym23), J
for trial in range(2):
    pm=[dict(enumerate(rng.dirichlet(np.ones(3)))) for _ in range(3)]
    r,J=run(3,pm); print("非iid m=3", {k:f"{v:.2e}" for k,v in r.items()})
p=dict(enumerate(rng.dirichlet(np.ones(3))))
r,J=run(3,[p,p,p]); print("iid m=3", {k:f"{v:.2e}" for k,v in r.items()})
