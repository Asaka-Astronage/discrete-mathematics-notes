import numpy as np, json
from fibre_lib import *
rows=[]
H=np.zeros((2,2,2)); H[0,:,:]=0.25
for e in (1e-1,1e-2,1e-3):
    mx=0; rec=None
    for t in range(300):
        nz=rng.dirichlet(np.ones(8)*rng.choice([0.2,1,5])).reshape(2,2,2); p=(1-e)*H+e*nz
        k,ds,df,lj=parts(p,p); _,dfs,dss=comp(p,p)
        if dfs/k>mx: mx=dfs/k; rec=(k,ds/k,df/k,dfs/k)
    print('near coset eps=%g  max dfib(sum)/k=%.5f at (k,dsum/k,dfib/k,dfibsum/k)='%(e,mx),tuple(round(float(x),5) for x in rec)); rows.append({'id':f'nearcoset_fibsum:F2^3,eps={e},n=300','max_ratio':float(mx),'k':float(rec[0])})
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
