import numpy as np
dx=1e-3; x=np.arange(-6,7,dx)
def h(p): p=p[p>1e-300]; return float(-(p*np.log(p)).sum()*dx)
U=((x>=0)&(x<1)).astype(float); U/=U.sum()*dx
for s in [0.1,0.3,1.0]:
    z=(x-0.5)/s; phi=np.exp(-z**2/2); He4=z**4-6*z**2+3
    def d(eps):
        g=phi*(1+eps*He4); g=np.clip(g,0,None); g/=g.sum()*dx
        conv=np.convolve(U,g[::-1],mode="same")*dx   # U−G の密度（G の中心 0.5 で対称なので向きは影響しない）
        return h(conv)-0.5*h(U)-0.5*h(g)
    e=1e-3; der=(d(e)-d(-e))/(2*e)
    print(f"σ={s}: d[U;G]={d(0):.6f}  一次の変分 ∂/∂ε = {der:.3e}")
# 対照：R の d の下限（同じ分散の Gauss の対）= ½log2
g=np.exp(-x**2/2); g/=g.sum()*dx; c=np.convolve(g,g,mode="same")*dx
print("d[G;G] =",round(h(c)-h(g),6)," ½log2 =",round(0.5*np.log(2),6))
