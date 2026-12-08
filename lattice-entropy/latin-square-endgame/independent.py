import itertools, math, sys
import numpy as np

def reduced_latin(n):
    out=[]; sq=[[None]*n for _ in range(n)]
    sq[0]=list(range(n))
    for i in range(n): sq[i][0]=i
    cells=[(i,j) for i in range(1,n) for j in range(1,n)]
    def bt(k):
        if k==len(cells): out.append([r[:] for r in sq]); return
        i,j=cells[k]
        for s in range(n):
            if s in sq[i][:j] or any(sq[t][j]==s for t in range(i)): continue
            sq[i][j]=s; bt(k+1); sq[i][j]=None
    bt(0); return out

def nullspace_mod(M,p):
    M=[r[:] for r in M]; m=len(M); nc=len(M[0]); piv=[]; r=0
    for c in range(nc):
        pr=next((k for k in range(r,m) if M[k][c]%p),None)
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]; inv=pow(M[r][c],p-2,p)
        M[r]=[x*inv%p for x in M[r]]
        for k in range(m):
            if k!=r and M[k][c]%p:
                f=M[k][c]; M[k]=[(a-f*b)%p for a,b in zip(M[k],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(nc) if c not in piv]; basis=[]
    for f in free:
        v=[0]*nc; v[f]=1
        for i,c in enumerate(piv): v[c]=(-M[i][f])%p
        basis.append(v)
    return basis

print("補題 L の全探索（F_p 上、変数 α(0..n-1), β, γ）")
for n in range(2,7):
    sqs=reduced_latin(n)
    line=[]
    for p in [3,5,7,11,13]:
        cnt=0
        for L in sqs:
            M=[]
            for i in range(n):
                for j in range(n):
                    row=[0]*(3*n); row[i]+=1; row[n+j]+=1; row[2*n+L[i][j]]+=1; M.append(row)
            B=nullspace_mod(M,p)
            if any(len(set(v[:n]))>1 for v in B): cnt+=1
        line.append(f"p={p}:{cnt}/{len(sqs)}")
    print(f"n={n} 方陣 {len(sqs)} 個  "+"  ".join(line))

# (2) dich_prod：直接の巡回畳み込み（FFT なし）、d[G;U_{Z/p}] = ½(log p − H(G)) を使う。
def H(P): P=P[P>1e-300]; return float(-(P*np.log(P)).sum())
def cconv(a,b):
    p=len(a); out=np.zeros(p)
    for k in np.nonzero(a>0)[0]: out+=a[k]*np.roll(b,k)
    return out
def neg(a): return np.roll(a[::-1],1)
print("\n二分法の反例（積の分布）。P_low は射影の下界、ただし d[G;U] = ½(log p − H(G))。")
for p in [31,101,211,401]:
    x=np.arange(p); s=math.sqrt(p)/2
    g=sum(np.exp(-((x-k*p)**2)/(2*s*s)) for k in range(-3,4)); g/=g.sum()
    b=np.zeros(p); b[0]=1-1/p; b[1]=1/p
    def st(v):
        h=H(v); d=H(cconv(v,neg(v)))-h
        S=v.copy()
        for _ in range(p-1): S=cconv(S,v)
        return h,d,H(S)-h
    hG,dG,DG=st(g); hB,dB,DB=st(b)
    r=int(round(dG/dB)); d=dG+r*dB; D=DG+r*DB
    dG0=0.5*hG; dGU=0.5*(math.log(p)-hG)
    Pl=min(dG0,dGU)/d
    print(f"p={p} r={r} d={d:.4f} Rbd={D/d:.3f} (/(p-1)={D/d/(p-1):.3f})  d[G;δ0]={dG0:.4f} d[G;U]={dGU:.4f}  "
          f"P_low(正)={Pl:.3f} (/log p={Pl/math.log(p):.3f})")
