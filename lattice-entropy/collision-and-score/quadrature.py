"""Direct quadrature for the triangle and beta densities."""
import numpy as np
from scipy import integrate
# 三角 f(x)=1−|x| on [−1,1]：φ(ξ)=sinc²(ξ/2)（sinc(u)=sin u/u）
def w_tri(x): u=x/2; s=np.sinc(u/np.pi); return s**4
# beta(3,3)：φ は数値
xs=np.linspace(0,1,20001); fb=30*xs**2*(1-xs)**2
def phi_b(t): return np.trapezoid(fb*np.exp(1j*t*xs),xs)
def D(wfun,T):
    t=np.linspace(-T,T,400001); w=wfun(t); w=np.where(w>1e-300,w,1e-300)
    return -np.trapezoid(w*np.log(w),t)/np.trapezoid(w,t)
print("tri D", D(w_tri,4000))
tb=np.linspace(-400,400,40001); wb=np.array([abs(phi_b(t))**2 for t in tb])
wb2=np.where(wb>1e-300,wb,1e-300); print("beta D", -np.trapezoid(wb2*np.log(wb2),tb)/np.trapezoid(wb2,tb))
# d₂：∫f² と ∫(f∗f̃)² を数値の畳み込みで
def d2(f,dx):
    g=np.convolve(f,f[::-1])*dx
    return -np.log(np.sum(g**2)*dx)+np.log(np.sum(f**2)*dx)
dx=1e-4; x=np.arange(-1,1+dx,dx); print("tri d2", d2(1-abs(x),dx))
x=np.arange(0,1+dx,dx); print("beta d2", d2(30*x**2*(1-x)**2,dx))
