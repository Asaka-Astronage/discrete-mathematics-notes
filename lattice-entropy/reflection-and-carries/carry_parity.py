"""Compute the carry term on four inputs with the same parity distribution."""
import itertools, math
from collections import defaultdict
from fractions import Fraction
def H(vals): return -sum(v*math.log(v) for v in vals if v>0)
def drift(p):
    J=defaultdict(float)
    for (a,pa),(b,pb),(c,pc),(d,pd) in itertools.product(p.items(),repeat=4):
        J[(a+b+c+d, c+d, b+d, b+c)]+=pa*pb*pc*pd
    def h(f):
        o=defaultdict(float)
        for k,v in J.items(): o[f(k)]+=v
        return H(o.values())
    HW=h(lambda t:t[0])
    return 2*((h(lambda t:(t[0],t[1]+t[2]))-HW)-(h(lambda t:(t[0],t[3]))-HW))
for name,p in [("unif{0,1}",{0:.5,1:.5}),("unif{0..3}",{i:.25 for i in range(4)}),("unif{0..7}",{i:1/8 for i in range(8)}),("{0:1/4,1:1/2,2:1/4} mod2 は(1/2,1/2)",{0:.25,1:.5,2:.25})]:
    pm=defaultdict(float)
    for x,v in p.items(): pm[x%2]+=v
    print(f"{name:40s} H(X mod 2)-log2={H(pm.values())-math.log(2):+.1e}  drift*={drift(p):.6f}")
