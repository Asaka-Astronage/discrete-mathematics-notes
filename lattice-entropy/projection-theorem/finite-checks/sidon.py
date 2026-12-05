import numpy as np
from signed_coordinates import allq, dkb, normd
for n in [4,6,8]:
    p = normd({10**i:1.0 for i in range(n)})
    q = allq(p,p); SJ = sum(q[j] for j in ('J1','J2','J3','J1p','J2p','J3p'))
    print(f"n={n}: k={q['k']:.4f} ΣJ={SJ:.3e} ΣJ/k={SJ/q['k']:.3e} δ^Z={dkb(p,p):.4f} δ^rob(f=a)={dkb(p,p,f=lambda v:v):.4f} (log n)/n={np.log(n)/n:.4f}")
