# search: sup of delta2/delta1 over iid laws on {0..n-1} in Z  (delta1=I(a+b:b+c|S), delta2=I(a-c:b-d|S,par))
import numpy as np, json, sys, io, contextlib
from scipy.optimize import minimize
import kstar_lib as K
rng=np.random.default_rng(int(sys.argv[1])); rows=[]
def sm(z): z=z-z.max(); e=np.exp(z); return e/e.sum()
for n in (4,6,9):
    best=(0,None)
    for trial in range(5 if n<9 else 3):
        z0=rng.normal(size=n)*rng.choice([0.5,2,5])
        def f(z):
            r=K.run("x",sm(z),quiet=True)
            d1=r["delta1_I(a+b:b+c|S)"]; d2=r["delta2_I(a-c:b-d|S,par)"]
            if d1<1e-9: return 0.0
            return -d2/d1
        res=minimize(f,z0,method='Nelder-Mead',options={'maxiter':500 if n<9 else 350,'xatol':1e-5,'fatol':1e-8})
        if -res.fun>best[0]: best=(-res.fun,sm(res.x))
    r=K.run(f"search_max_delta2_over_delta1,n={n}",best[1],quiet=True); r["ratio_delta2_over_delta1"]=best[0]; r["p"]=best[1].tolist()
    r["id"]=f"Z_Kstar_search:n={n}"; print(r,flush=True); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
