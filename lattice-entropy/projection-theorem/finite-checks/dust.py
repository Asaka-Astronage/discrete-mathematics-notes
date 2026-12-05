import numpy as np, math
from signed_coordinates import allq, dkb, normd, conv
def v2(x):
    x = np.asarray(x).astype(np.int64); out = np.full(x.shape, 99)
    nz = x != 0; y = np.abs(x[nz]); c = np.zeros(y.shape, dtype=np.int64)
    while True:
        m = (y % 2 == 0)
        if not m.any(): break
        c[m] += 1; y[m] //= 2
    out[nz] = c; return out
for t in [1e-3, 1e-4, 1e-5]:
    p = normd({0:1-4*t, 1:t, -1:t, 2:t, -2:t})
    q = allq(p,p); SJ = sum(q[j] for j in ('J1','J2','J3','J1p','J2p','J3p'))
    b = normd(conv(p,p,-1))
    print(f"t={t:.0e}: k={q['k']:.3e} ΣJ/k={SJ/q['k']:.3e} δ^Z/k={dkb(p,p)/q['k']:.3f} m^Z/k={q['m']/q['k']:.3f} "
          f"δ^rob(f=v2(a))/k<={dkb(p,p,f=v2)/q['k']:.3e} m^rob(f=v2)/k<={dkb(b,b,f=v2)/q['k']:.3e}")
