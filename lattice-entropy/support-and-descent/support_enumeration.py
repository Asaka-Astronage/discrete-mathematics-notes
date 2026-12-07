# 後半 (a)：補題 S（周期の二分）・S5・Kneser・ギャップを小さい群で総当たり（整数の厳密な比較）。θ=(1+η)/2=5/9。
import numpy as np, itertools, json, sys
from math import log, sqrt
ETA_NUM,ETA_DEN=1,9   # η=1/9, θ=5/9 : g>θ ⇔ 9*num > 5*den
def groups():
    yield "F2^2",4,lambda x,y:x^y,lambda x:x
    yield "F2^3",8,lambda x,y:x^y,lambda x:x
    for N in (5,6,7,8,9): yield f"Z/{N}",N,(lambda N:lambda x,y:(x+y)%N)(N),(lambda N:lambda x:(-x)%N)(N)
    # Z/2 x Z/4
    def add24(x,y): return ((x//4+y//4)%2)*4+((x%4+y%4)%4)
    def neg24(x): return (x//4)*4+((-(x%4))%4)
    yield "Z2xZ4",8,add24,neg24
def Hent(p):
    p=np.asarray(p,float); p=p[p>0]; return float(-(p*np.log(p)).sum())
def analyse(N,add,neg,w1,w2):
    """w1,w2: 整数の重み（長さ N）。T3w を整数で判定し、補題 S の各項を確かめる。"""
    A=[x for x in range(N) if w1[x]]; B=[x for x in range(N) if w2[x]]
    M1=sum(w1); M2=sum(w2)
    D=set(add(a,neg(b)) for a in A for b in B)
    As=set(A); Bs=set(B)
    g=[sum(w2[b] for b in B if add(x,neg(b)) in D) for x in range(N)]   # /M2
    h=[sum(w1[a] for a in A if add(a,neg(y)) in D) for y in range(N)]   # /M1
    t3w=all(9*g[x]<=5*M2 for x in range(N) if x not in As) and all(9*h[y]<=5*M1 for y in range(N) if y not in Bs)
    if not t3w: return None
    st=lambda S:set(t for t in range(N) if all(add(s,t) in S for s in S))
    HA,HB,HD=st(As),st(Bs),st(D)
    r2=[sum(w2[b] for b in B if add(b,t) in Bs) for t in range(N)]
    r1=[sum(w1[a] for a in A if add(a,t) in As) for t in range(N)]
    S2=(HA==HB==HD)
    S3=all((t in HA) or (9*r1[t]<=5*M1 and 9*r2[t]<=5*M2) for t in range(N))
    S4=len(D)>=len(A)+len(B)-len(HD)
    rD=[sum(w1[a]*w2[b] for a in A for b in B if add(add(a,neg(b)),t) in D) for t in range(N)]
    S7=all(9*rD[t]<=5*M1*M2+4*min(r1[t]*M2,r2[neg(t)]*M1) for t in range(N))   # P(Z+t∈D) ≤ θ+(1-θ)min(r1(t),r2(-t))、整数
    coset=(len(A)==len(HA) and len(B)==len(HA))
    # 商の原子
    def maxatom(w,S,M):
        seen={}
        for s in S:
            key=min(add(s,t) for t in HA); seen[key]=seen.get(key,0)+w[s]
        return max(seen.values()),M
    a1=maxatom(w1,A,M1); a2=maxatom(w2,B,M2)
    S5=((9*a2[0]<=5*a2[1]) or len(B)==len(HA)) and ((9*a1[0]<=5*a1[1]) or len(A)==len(HA))
    m1=np.array(w1,float)/M1; m2=np.array(w2,float)/M2
    def diff(p,q):
        o=np.zeros(N)
        for x in range(N):
            if p[x]==0: continue
            for y in range(N):
                if q[y]: o[add(x,neg(y))]+=p[x]*q[y]
        return o
    k=Hent(diff(m1,m2))-.5*Hent(m1)-.5*Hent(m2)
    d11=Hent(diff(m1,m1))-Hent(m1); d22=Hent(diff(m2,m2))-Hent(m2)
    # β_i = P(X + X' - X'' ∈ supp)
    def beta(m,S):
        T=diff(m,m); return float(sum(m[b]*T[t] for b in range(N) if m[b] for t in range(N) if T[t] and add(b,t) in S))
    b1,b2=beta(m1,As),beta(m2,Bs)
    return dict(S7=S7,S2=S2,S3=S3,S4=S4,S5=S5,coset=coset,k=k,d11=d11,d22=d22,b1=b1,b2=b2,nA=len(A),nB=len(B),nH=len(HA))
rng=np.random.default_rng(7)
rows=[]; c0=(8/9)**4/64
for name,N,add,neg in groups():
    stats=dict(pairs=0,t3w=0,noncoset=0,bad=0); mind=9e9; maxrD=0.0; mink=9e9; maxbeta_nc=0; minbeta_viol=0; ex=None; gapbad=0; pinsk_bad=0
    def feed(w1,w2):
        global mink,maxbeta_nc,ex,gapbad,pinsk_bad,mind,maxrD
        stats['pairs']+=1
        r=analyse(N,add,neg,w1,w2)
        if r is None: return
        stats['t3w']+=1
        if not(r['S2'] and r['S3'] and r['S4'] and r['S5']): stats['bad']+=1; print("補題 S の破れ!",name,w1,w2,r)
        if r['b1']<np.exp(-r['d11'])-1e-12 or r['b2']<np.exp(-r['d22'])-1e-12 or r['b1']<1-sqrt(2*r['d11'])-1e-12 or r['b2']<1-sqrt(2*r['d22'])-1e-12: pinsk_bad+=1
        if not r['S7']: stats['bad']+=1; print('S7 の破れ',name,w1,w2)
        if not r['coset']:
            stats['noncoset']+=1
            if r['k']<mink: mink=r['k']; ex=(list(map(int,w1)),list(map(int,w2)),r)
            maxbeta_nc=max(maxbeta_nc,min(r['b1'],r['b2']))
            mind=min(mind,max(r['d11'] if r['nA']>r['nH'] else 0,r['d22'] if r['nB']>r['nH'] else 0))
            if max(r['d11'],r['d22'])<np.log(81/65): gapbad+=1
    if N<=8:
        for a in range(1,2**N):
            w1=[(a>>i)&1 for i in range(N)]
            for b in range(1,2**N):
                feed(w1,[(b>>i)&1 for i in range(N)])
        mode="一様・全ての (A,B)"
    else:
        for a in range(1,2**N):
            w1=[(a>>i)&1 for i in range(N)]
            for b in rng.integers(1,2**N,size=120):
                feed(w1,[(int(b)>>i)&1 for i in range(N)])
        mode="一様・A 全部×B 乱数120"
    u=dict(stats)
    # 整数の重み（非一様）：乱数
    for _ in range(60000 if N<=8 else 20000):
        w1=[int(v) for v in rng.integers(0,7,size=N)*(rng.random(N)<rng.choice([.4,.7,1.]))]
        w2=[int(v) for v in rng.integers(0,7,size=N)*(rng.random(N)<rng.choice([.4,.7,1.]))]
        if sum(w1)==0 or sum(w2)==0: continue
        feed(w1,w2)
    print(f"{name}: {mode} 対={u['pairs']} T3w={u['t3w']} 非剰余類={u['noncoset']} / 重みつき込み 対={stats['pairs']} T3w={stats['t3w']} 非剰余類={stats['noncoset']} 補題Sの破れ={stats['bad']} Pinskerの破れ={pinsk_bad} ギャップの破れ(max d_ii<log(81/65)=0.2201)={gapbad} 非剰余類の側の d_ii の最小={mind if mind<9e9 else None} 非剰余類の最小k={mink if mink<9e9 else None} 非剰余類の max min(β1,β2)={maxbeta_nc:.4f}")
    if ex: print("   最小kの非剰余類の例:",ex[0],ex[1],{k:(round(v,5) if isinstance(v,float) else v) for k,v in ex[2].items()})
    rows.append(dict(id=f"lemmaS_exhaust:group={name}",k=(mink if mink<9e9 else None),e2_pass=None,pairs=stats['pairs'],t3w=stats['t3w'],noncoset=stats['noncoset'],lemmaS_viol=stats['bad'],pinsker_viol=pinsk_bad,gap_viol=gapbad,min_dii_noncoset_side=(mind if mind<9e9 else None),max_min_beta_noncoset=maxbeta_nc,example=(dict(w1=ex[0],w2=ex[1]) if ex else None)))
    sys.stdout.flush()
from pathlib import Path
expected = {r["id"]: r for r in json.loads(Path(__file__).with_name("support-rows.json").read_text())}
for r in rows:
    other = expected[r["id"]]
    for key in ("pairs","t3w","noncoset","lemmaS_viol","pinsker_viol","gap_viol"):
        assert r[key] == other[key], (r["id"], key)
print("Verified", sum(r["pairs"] for r in rows), "pairs on", len(rows), "groups")
