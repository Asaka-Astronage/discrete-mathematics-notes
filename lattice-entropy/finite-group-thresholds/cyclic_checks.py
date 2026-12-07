import json, itertools, numpy as np
from pathlib import Path
ROOT=Path(__file__).with_name("threshold-rows.json")
rows={r["id"]:r for r in json.load(open(ROOT))}
def H(p):
    p=np.asarray(p,float).ravel(); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
def diff(a,b,shape):  # 分布 a−b（G = Π Z/m_i）
    A=np.asarray(a,float).reshape(shape); B=np.asarray(b,float).reshape(shape)
    out=np.zeros(shape)
    for x in itertools.product(*[range(m) for m in shape]):
        if A[x]==0: continue
        out+=A[x]*np.roll(B[tuple(slice(None,None,-1) for _ in shape)], shift=[xi+1 for xi in x], axis=tuple(range(len(shape))))
    return out
def d(a,b,shape): return H(diff(a,b,shape))-0.5*H(a)-0.5*H(b)
def subgroups(shape):
    els=list(itertools.product(*[range(m) for m in shape])); subs=set()
    def gen(gs):
        S={tuple(0 for _ in shape)}; ch=True
        while ch:
            ch=False
            for s in list(S):
                for g in gs:
                    t=tuple((si+gi)%m for si,gi,m in zip(s,g,shape))
                    if t not in S: S.add(t); ch=True
        return frozenset(S)
    for g1 in els:
        for g2 in els: subs.add(gen([g1,g2]))
    return subs
def unif(S,shape):
    u=np.zeros(shape)
    for s in S: u[s]=1
    return u/u.sum()
def thr(r,shape):
    n1,n2,x1,x2=[np.array(r[k]).reshape(shape) for k in ("nu1","nu2","x1","x2")]
    k=d(x1,x2,shape); D=d(n1,x1,shape)+d(n2,x2,shape)
    A=min(d(n1,unif(S,shape),shape)+d(n2,unif(S,shape),shape) for S in subgroups(shape))
    return k,D,A,k/(A-D)
for rid,shape in [("Z/8:c_free:slsqp",(8,)),("Z/9:c_free:slsqp",(9,)),("Z11xZ11:embed_Z11_gauss0.8025",(11,11))]:
    k,D,A,t=thr(rows[rid],shape); print(f"{rid}: k={k:.6f} D={D:.6f} minA={A:.6f} eta_thr={t:.6f}  (報告 eta_thr_numeric/eta_up={rows[rid].get('eta_thr_numeric',rows[rid]['eta_up']):.6f})")
# Z/p の巻いた Gauss（4つとも同じ）を自前で
for p,s in [(2053,10.963703941616961),(2039,None)]:
    x=np.arange(p); c=np.minimum(x,p-x)
    best=None
    for sig in ([s] if s else np.linspace(8,16,401)):
        g=np.exp(-c**2/(2*sig**2)); g/=g.sum()
        S=np.real(np.fft.ifft(np.fft.fft(g)*np.conj(np.fft.fft(g)))); S=np.clip(S,0,None); S/=S.sum()
        k=H(S)-H(g); D=2*k; A=min(H(g), np.log(p)-H(g))
        tau=k+(D)/9; t0=A/9
        if best is None or tau-t0<best[0]: best=(tau-t0,sig,k,tau,t0,k/(A-D))
    print(f"Z/{p}: margin(t0−τ)={-best[0]:+.4e} sigma={best[1]:.4f} k={best[2]:.6f} tau={best[3]:.8f} tau_k0={best[4]:.8f} eta_thr={best[5]:.6f}  式 log2/log(p/4)={np.log(2)/np.log(p/4):.6f}")
