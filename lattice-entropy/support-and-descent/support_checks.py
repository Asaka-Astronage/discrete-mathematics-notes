# 査読用の独立検算（K5）。有限可換群 G = Z/n1 x Z/n2（x+x=0 が効かない群を主に）。nats。
import numpy as np, itertools, math
rng=np.random.default_rng(7)
out=[]
def say(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)
def H(p):
    p=np.asarray(p,float).ravel(); p=p[p>1e-300]; return float(-(p*np.log(p)).sum())
class G:
    def __init__(s,ns):
        s.ns=ns; s.els=list(itertools.product(*[range(n) for n in ns])); s.N=len(s.els)
        s.idx={e:i for i,e in enumerate(s.els)}
        s.add=np.array([[s.idx[tuple((a+b)%n for a,b,n in zip(x,y,ns))] for y in s.els] for x in s.els])
        s.neg=np.array([s.idx[tuple((-a)%n for a,n in zip(x,ns))] for x in s.els])
        s.sub=s.add[:,s.neg]  # sub[i,j]=i-j
    def conv_sub(s,a,b):  # law of X-Y
        c=np.zeros(s.N); np.add.at(c,s.sub.ravel(),np.outer(a,b).ravel()); return c
    def d(s,a,b): return H(s.conv_sub(a,b))-0.5*H(a)-0.5*H(b)
    def stab(s,S):
        S=set(S); return {t for t in range(s.N) if {s.add[x,t] for x in S}==S}
theta_of=lambda eta:(1+eta)/2
eta=1/9; th=theta_of(eta)
def gh(Gr,m1,m2):
    A=set(np.nonzero(m1)[0]); B=set(np.nonzero(m2)[0])
    D={Gr.sub[a,b] for a in A for b in B}
    g=np.array([sum(m2[b] for b in B if Gr.sub[x,b] in D) for x in range(Gr.N)])
    hh=np.array([sum(m1[a] for a in A if Gr.sub[a,y] in D) for y in range(Gr.N)])
    return A,B,D,g,hh
def T3w(Gr,m1,m2):
    A,B,D,g,hh=gh(Gr,m1,m2)
    ok=all(g[x]<=th+1e-12 for x in range(Gr.N) if x not in A) and all(hh[y]<=th+1e-12 for y in range(Gr.N) if y not in B)
    return ok,A,B,D,g,hh
def r(Gr,m,S,t): return sum(m[a] for a in S if Gr.add[a,t] in S)
stats=dict(n=0,t3w=0,noncoset=0,viol=0,minkG=9,minslackG=9,minJ2=9,minJ=9)
for ns in [(7,),(9,),(12,),(2,4),(3,3),(2,2,3),(15,)]:
    Gr=G(ns)
    for trial in range(1500):
        sA=rng.integers(1,min(6,Gr.N)); sB=rng.integers(1,min(6,Gr.N))
        A=rng.choice(Gr.N,sA,replace=False); B=rng.choice(Gr.N,sB,replace=False)
        m1=np.zeros(Gr.N); m1[A]=rng.dirichlet(np.ones(sA)); m2=np.zeros(Gr.N); m2[B]=rng.dirichlet(np.ones(sB))
        # 閉包の反復（(T3w) を破る点を小さい重みで足す）
        for it in range(20):
            ok,A_,B_,D,g,hh=T3w(Gr,m1,m2)
            if ok: break
            badA=[x for x in range(Gr.N) if x not in A_ and g[x]>th]; badB=[y for y in range(Gr.N) if y not in B_ and hh[y]>th]
            for x in badA: m1[x]=rng.random()*0.5*m1.max()
            for y in badB: m2[y]=rng.random()*0.5*m2.max()
            m1/=m1.sum(); m2/=m2.sum()
        stats['n']+=1
        # 命題 J2（T3 不要）
        Z=Gr.conv_sub(m1,m2); A_=set(np.nonzero(m1)[0]); B_=set(np.nonzero(m2)[0])
        k=H(Z)-0.5*H(m1)-0.5*H(m2)
        # psi2 = E_b log 1/P(X1-X2'+b in A)
        P1=Gr.conv_sub(m1,m2)  # law of X1-X2'
        psi2=sum(m2[b]*-math.log(sum(P1[z] for z in range(Gr.N) if Gr.add[z,b] in A_)) for b in B_)
        # psi1 = E_a log 1/P(X2-X1'+a in B)
        P2=Gr.conv_sub(m2,m1)
        psi1=sum(m1[a]*-math.log(sum(P2[z] for z in range(Gr.N) if Gr.add[z,a] in B_)) for a in A_)
        I2=H(Z)-H(m1); I1=H(Z)-H(m2)
        stats['minJ2']=min(stats['minJ2'],I1-psi1,I2-psi2)
        # 補題 J：beta >= exp(-d[X;X])
        for m,S in [(m1,A_),(m2,B_)]:
            T=Gr.conv_sub(m,m); beta=sum(T[t]*r(Gr,m,S,t) for t in range(Gr.N))
            stats['minJ']=min(stats['minJ'],beta-math.exp(-Gr.d(m,m)))
        ok,A_,B_,D,g,hh=T3w(Gr,m1,m2)
        if not ok: continue
        stats['t3w']+=1
        Hs=Gr.stab(A_); v=[]
        if Gr.stab(B_)!=Hs or Gr.stab(D)!=Hs: v.append('S2')
        for t in range(Gr.N):
            if t not in Hs and (r(Gr,m1,A_,t)>th+1e-12 or r(Gr,m2,B_,t)>th+1e-12): v.append('S3')
        # 商と原子
        rep={x:min(Gr.add[x,hh_] for hh_ in Hs) for x in range(Gr.N)}
        def atoms(m):
            a={}
            for x in range(Gr.N): a[rep[x]]=a.get(rep[x],0)+m[x]
            return a
        at1,at2=atoms(m1),atoms(m2)
        coset1=len({rep[x] for x in A_})==1 and len(A_)==len(Hs)
        coset2=len({rep[x] for x in B_})==1 and len(B_)==len(Hs)
        if max(at2.values())>th+1e-12 and not coset2: v.append('S5')
        if max(at1.values())>th+1e-12 and not coset1: v.append('S5')
        # S7
        for t in range(Gr.N):
            pz=sum(Z[z] for z in range(Gr.N) if Gr.add[z,t] in D)
            if pz>th+(1-th)*min(r(Gr,m1,A_,t),r(Gr,m2,B_,Gr.neg[t]))+1e-12: v.append('S7')
        # 定理 G
        lbG=0.5*sum(m2[b]*-math.log(th+(1-th)*at2[rep[b]]) for b in B_)+0.5*sum(m1[a]*-math.log(th+(1-th)*at1[rep[a]]) for a in A_)
        stats['minslackG']=min(stats['minslackG'],k-lbG)
        if not (coset1 and coset2):
            stats['noncoset']+=1; stats['minkG']=min(stats['minkG'],k)
        # 商に (T3w) が降りるか（g が H の剰余類で一定）
        for x in range(Gr.N):
            for hh_ in Hs:
                if abs(g[x]-g[Gr.add[x,hh_]])>1e-12: v.append('descend')
        if v: stats['viol']+=1; say('VIOL',ns,v[:3])
say(f"K5 checks over Z/7,Z/9,Z/12,Z2xZ4,Z3xZ3,Z2xZ2xZ3,Z/15: pairs={stats['n']}, (T3w) pairs={stats['t3w']}, non-coset (T3w)={stats['noncoset']}, pairs violating S2/S3/S5/S7/descent={stats['viol']}")
say(f"  Theorem G: min(k - bound)={stats['minslackG']:.3e}; min k over non-coset (T3w)={stats['minkG']:.5f} vs 1/2 log(81/65)={0.5*math.log(81/65):.5f}")
say(f"  Prop J2 (all pairs, no T3): min(I_i-psi_i)={stats['minJ2']:.3e}; Lemma J: min(beta-e^-d)={stats['minJ']:.3e}")

# T3 の展開：Z/9、非対称な対・参照、x∉A。(Δτ - c ε log(1/ε))/ε が有界に収束するか
Gr=G((9,))
m1=np.zeros(9); m1[[0,1,3]]=[.5,.3,.2]; m2=np.zeros(9); m2[[0,2]]=[.6,.4]
n1=np.zeros(9); n1[[0,4]]=[.7,.3]; n2=rng.dirichlet(np.ones(9))
def tau(a,b): return Gr.d(a,b)+eta*(Gr.d(n1,a)+Gr.d(n2,b))
A_={0,1,3}; D={Gr.sub[a,b] for a in A_ for b in [0,2]}; A0={Gr.sub[a,n] for a in A_ for n in [0,4]}
for x in [5,7]:
    f12=sum(m2[b] for b in [0,2] if Gr.sub[x,b] not in D); f10=sum(n1[n] for n in [0,4] if Gr.sub[x,n] not in A0)
    c=f12+eta*f10-0.5*(1+eta)
    rows=[]
    for e in [1e-3,1e-5,1e-7,1e-9]:
        me=(1-e)*m1; me[x]+=e
        dt=tau(me,m2)-tau(m1,m2); rows.append(f"{(dt-c*e*math.log(1/e))/e:.5f}")
    say(f"T3 expansion Z/9 x={x}: coef c={c:.5f}, (Δτ-c ε log1/ε)/ε at ε=1e-3..1e-9: {rows}")

# 商の E2 の二つの部品：d ≥ d[π]+d[X|π;Y|π]、d[X0;X|πX] ≤ d[X0;X]+½H(πX)（Z/12, K={0,4,8}）
Gr=G((12,)); K=[0,4,8]; worst1=worst2=9
for _ in range(300):
    a,b,n=[rng.dirichlet(np.ones(12)*0.5) for _ in range(3)]
    pa=np.array([a[i::4].sum() for i in range(4)]); pb=np.array([b[i::4].sum() for i in range(4)])
    G4=G((4,)); dpi=G4.d(pa,pb)
    dc=0
    for i in range(4):
        for j in range(4):
            if pa[i]<1e-15 or pb[j]<1e-15: continue
            ai=np.zeros(12); ai[i::4]=a[i::4]/pa[i]; bj=np.zeros(12); bj[j::4]=b[j::4]/pb[j]
            dc+=pa[i]*pb[j]*Gr.d(ai,bj)
    worst1=min(worst1,Gr.d(a,b)-dpi-dc)
    dc0=0
    for i in range(4):
        ai=np.zeros(12); ai[i::4]=a[i::4]/pa[i]; dc0+=pa[i]*Gr.d(n,ai)
    worst2=min(worst2,Gr.d(n,a)+0.5*H(pa)-dc0)
say(f"quotient-E2 parts (Z/12, K=<4>): min[d-d_pi-d_cond]={worst1:.3e} (>=0), min[d[X0;X]+H(piX)/2 - d[X0;X|piX]]={worst2:.3e} (>=0)")
