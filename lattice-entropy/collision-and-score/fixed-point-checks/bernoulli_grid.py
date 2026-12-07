"""Numerical Bernoulli objectives and finite-difference derivatives for the optional searches."""
import numpy as np
def hb(p):
    p=np.clip(p,1e-15,1-1e-15); return -(p*np.log(p)+(1-p)*np.log(1-p))
def conv(a,b): return a*(1-b)+b*(1-a)
def tau(p1,p2,q1,q2,eta):
    return (hb(conv(p1,p2))-0.5*hb(p1)-0.5*hb(p2)+eta*(hb(conv(q1,p1))-0.5*hb(q1)-0.5*hb(p1))+eta*(hb(conv(q2,p2))-0.5*hb(q2)-0.5*hb(p2)))
def grad(v,q1,q2,eta,h=1e-7):
    p1,p2=v; return np.array([(tau(p1+h,p2,q1,q2,eta)-tau(p1-h,p2,q1,q2,eta))/(2*h),(tau(p1,p2+h,q1,q2,eta)-tau(p1,p2-h,q1,q2,eta))/(2*h)])
def hess(v,q1,q2,eta,h=1e-5):
    Hm=np.zeros((2,2))
    for i in range(2):
        e=np.zeros(2); e[i]=h; Hm[:,i]=(grad(v+e,q1,q2,eta)-grad(v-e,q1,q2,eta))/(2*h)
    return 0.5*(Hm+Hm.T)
