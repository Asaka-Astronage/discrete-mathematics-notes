from energy_lib import *

def parts(p,q):
    f1,_=FR(p); f2,_=FR(q)
    k=d2(p,q); ds=-np.log(np.mean(f1**2*f2**2)/np.mean(f1*f2)); lj=np.log(J(p,q)); return k,ds,2*k-ds-lj,lj
def comp(p,q):
    k=d2(p,q); r=np.fft.ifftn(np.fft.fftn(p)*np.fft.fftn(q)).real; r=np.clip(r,0,None); r/=r.sum()
    k2_,ds,df,lj=parts(r,r); return k,df,ds   # df = escort fibre distance of the sum pair ; ds = double-sum
def cr(p,q):
    k,df,ds=comp(p,q); return df/k if k>1e-5 else 0.0
