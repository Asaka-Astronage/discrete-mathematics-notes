import numpy as np, json, kstar_lib as K
x=np.arange(-30,31).astype(float); G=np.exp(-x**2/72); G/=G.sum(); rows=[]
for t in (1e-2,1e-3):
    for pos in (25,24):
        p=(1-t)*G.copy(); p[30+pos]+=t
        r=K.run(f"dGauss6+dust,t={t},pos={pos}",p,quiet=True); r["ratio_delta2_over_delta1"]=r["delta2_I(a-c:b-d|S,par)"]/r["delta1_I(a+b:b+c|S)"]
        print({k:(float(v) if not isinstance(v,(str,bool)) else v) for k,v in r.items()}); rows.append(r)
print(json.dumps({"rows":rows}, default=float, ensure_ascii=False))
