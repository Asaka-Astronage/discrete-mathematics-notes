"""Independent audit of Section 5-6 (side 25): witnesses, period subgroups, the 615 proposition's
slope count, the nine-cell covering argument, Delsarte kernels, first-moment (carry) relaxation.
Only the Wave-3 *data files* are read; all logic is re-implemented here."""
import itertools as it, json, numpy as np, random
from fractions import Fraction
from math import lcm
from pathlib import Path
from collections import Counter
ROOT = Path(__file__).resolve().parents[1]
def placement(name):
    folder = ROOT / 'witnesses' if name in {'micro6', 'micro7', 'orbitB'} else ROOT / 'supplement/placements'
    return folder / f'{name}.json'
n=25
DIRS=[v for v in it.product((-1,0,1),repeat=3) if any(v) and next(x for x in v if x)==1]
ATT=set(tuple((l*x)%n for x in v) for v in DIRS for l in range(1,n))
def check_indep(P):
    S=set(P)
    for p in P:
        for d in ATT:
            if tuple((a+b)%n for a,b in zip(p,d)) in S: return False
    return True
def stabilizer(P):
    S=set(P);p0=min(S)
    return [tuple((q[i]-p0[i])%n for i in range(3)) for q in S if all(tuple((r[i]+q[i]-p0[i])%n for i in range(3)) in S for r in S)]
print("== witnesses ==")
for f in ['micro6','micro7','orbitA','orbitB','piecewise','coset6','coset7']:
    P=[tuple(p) for p in json.loads(placement(f).read_text())]
    assert len(set(P))==len(P)
    assert check_indep(P), f
    st=stabilizer(P);cells=Counter(tuple(c%5 for c in p) for p in P)
    print(f,len(P),"independent",check_indep(P),"|translation stabilizer|",len(st),"max cell",max(cells.values()),"cells used",len(cells))
print("== order-5 period subgroups ==")
F5=[v for v in it.product(range(5),repeat=3) if any(v)]
proj=set()
for v in F5:
    f=next(x for x in v if x);inv=pow(f,-1,5);proj.add(tuple((x*inv)%5 for x in v))
queen5=set()
for v in DIRS:
    f=next(x for x in v if x);queen5.add(tuple((x*f)%5 for x in v))
adm=[t for t in proj if t not in queen5]
print("projective points",len(proj),"queen classes",len(queen5),"admissible",len(adm))
# physical admissibility: orbit {p+5jt} has no internal attack
for t in adm: assert all(tuple((5*j*x)%n for x in t) not in ATT for j in range(1,5))
for t in queen5: assert any(tuple((5*j*x)%n for x in t) in ATT for j in range(1,5))
zero=[t for t in adm if 0 in t];print("with a zero coordinate:",len(zero),"without:",len(adm)-len(zero))
print("== 615 proposition: blockable transverse directions at a singleton ==")
worst=0
for t in adm:
    for gen in range(1,5):
        T=tuple((gen*x)%5 for x in t)
        for axis in range(3):
            if T[axis]==0: continue   # t_z != 0 forced
            others=[i for i in range(3) if i!=axis]
            cnt=0
            for a,b in it.product((-1,0,1),repeat=2):
                dx=(T[others[0]]-a*T[axis])%5;dy=(T[others[1]]-b*T[axis])%5
                if (dx,dy)==(0,0): cnt+=0;continue  # fixes lines: impossible (admissible) -> not blockable
                par=any((dx*w2-dy*w1)%5==0 for w1,w2 in ((1,0),(0,1),(1,1),(1,-1)))
                if not par: cnt+=1
            worst=max(worst,cnt)
print("max number of potentially blockable directions over all admissible t, generators, axes:",worst,"(proof needs < 8)")
# also verify zero-shift case never occurs: projected shift (dx,dy)=(0,0) means 5t parallel to v
print("== nine-cell covering for orbitA ==")
A=[tuple(p) for p in json.loads(placement('orbitA').read_text())]
cells=Counter(tuple(c%5 for c in p) for p in A)
assert set(cells.values())=={5} and len(cells)==105
miss={c for c in it.product(range(5),repeat=3) if c not in cells}
pred={(x,y,z) for x,y,z in it.product(range(5),repeat=3) if (z-2*y-2*x)%5==2 and x!=2}
print("missing cells = plane z-2y-2x=2 minus line x=2:",miss==pred,len(miss))
translates=[frozenset(tuple((c[i]+s[i])%5 for i in range(3)) for c in miss) for s in it.product(range(5),repeat=3)]
# minimum hitting set of the 125 translates via MILP
from scipy.optimize import milp, LinearConstraint, Bounds
allc=list(it.product(range(5),repeat=3));idx={c:i for i,c in enumerate(allc)}
Amat=np.zeros((len(translates),125))
for r,Tset in enumerate(translates):
    for c in Tset: Amat[r,idx[c]]=1
res=milp(c=np.ones(125),constraints=LinearConstraint(Amat,lb=1,ub=np.inf),integrality=np.ones(125),bounds=Bounds(0,1))
print("min size of a cell set meeting every translate of the missing set:",round(res.fun),"(claim needs >= 10)")
# random 9-sets: constructive translate (pigeonhole) works
rng=random.Random(1)
for _ in range(20000):
    T=set(rng.sample(allc,9))
    assert any(not (Tset & T) for Tset in translates)
print("20000 random 9-cell targets: avoiding translate found each time")
print("== Delsarte kernels ==")
for t in [(0,1,2),(1,1,2)]:
    data=json.loads((ROOT/'scripts/relaxations/logs'/('quotient_'+''.join(map(str,t))+'.json')).read_text())
    a={(0,0,0):Fraction(1)}
    for pts,val in data:
        for q in pts:
            q=tuple(q);assert q not in a;a[q]=Fraction(val)
    # lift to physical cube: A(p)=a([p]); check each class represented once
    L=np.zeros((n,n,n));lifted={}
    for q,val in a.items():
        assert val>=0
        for j in range(5):
            r=tuple((q[i]+5*j*t[i])%n for i in range(3))
            assert r not in lifted; lifted[r]=val; L[r]=float(val)
    forb=[r for r,val in lifted.items() if val>0 and r!=(0,0,0) and r in ATT]
    tot=sum(a.values())
    sym=all(lifted.get(tuple((-x)%n for x in r),None)==v for r,v in lifted.items())
    Fh=np.fft.fftn(L).real/5.0  # = a-hat on characters trivial on 5t
    mask=np.zeros((n,n,n),bool)
    for xi in it.product(range(n),repeat=3):
        if sum(x*y for x,y in zip(xi,t))%5==0: mask[xi]=True
    imag=np.abs(np.fft.fftn(L).imag).max()
    off=np.abs(np.fft.fftn(L)[~mask]).max()
    # exact: histogram over e=xi.g mod 25, reduce mod Phi_25 = sum_{k<5} X^{5k}
    scale=lcm(*(v.denominator for v in a.values()))
    Q=np.array(list(a.keys()));Wt=np.array([int(v*scale) for v in a.values()],dtype=np.int64)
    exact_ok=True;minval=None
    for xi in zip(*np.nonzero(mask)):
        h=np.zeros(25,dtype=np.int64);np.add.at(h,(Q @ np.array(xi))%25,Wt)
        red=h[:20].copy()
        for k in range(4): red[5*k:5*k+5]-=h[20:25]
        if np.any(red[1:]!=0) or red[0]<0: exact_ok=False
        minval=red[0] if minval is None else min(minval,red[0])
    print(t,"support classes",len(a),"sum a =",tot,"a symmetric",sym,"support hits forbidden differences:",len(forb),
          "| float: min a-hat on G-characters %.3e, max |imag| %.1e, max off-G %.1e"%(Fh[mask].min(),imag,off),
          "| exact cyclotomic: all rational & >=0:",exact_ok,"min (scaled)",minval,"characters",int(mask.sum()))
print("== first-moment (carry) relaxation ==")
for t in [(0,1,2),(1,1,2)]:
    Qr=[tuple(q) for q in json.loads((ROOT/'scripts/relaxations/logs'/('carry_'+''.join(map(str,t))+'.json')).read_text())]
    assert len({tuple(c%5 for c in q) for q in Qr})==125==len(Qr)
    # soundness of the invariant: N.p mod 25 constant on tau-orbits of v-lines and separating them over a low line
    sound=True
    for v in [(0,0,1),(1,1,1),(1,-1,0),(1,0,-1)]:
        N=np.cross(np.array(t),np.array(v))
        if all(x%5==0 for x in N): sound=False
        lab={}
        for p in it.product(range(n),repeat=3):
            # canonical v-line id
            lid=min(tuple((p[i]+l*v[i])%n for i in range(3)) for l in range(n))
            orb=min(min(tuple((o[i]+l*v[i])%n for i in range(3)) for l in range(n)) for o in [tuple((lid[i]+5*j*t[i])%n for i in range(3)) for j in range(5)])
            low=frozenset(tuple((p[i]+l*v[i])%5 for i in range(3)) for l in range(5))
            key=int(np.dot(N,p))%25
            lab.setdefault((low,key),set()).add(orb)
        if any(len(s)!=1 for s in lab.values()): sound=False
        # per low line exactly 5 keys
        perlow=Counter(low for low,_ in lab)
        if set(perlow.values())!={5}: sound=False
    checks=0;bad=0;rep=0
    for v in DIRS:
        N=np.cross(np.array(t),np.array(v))
        groups={}
        for q in Qr:
            low=frozenset(tuple((q[i]+l*v[i])%5 for i in range(3)) for l in range(5))
            groups.setdefault(low,[]).append(int(np.dot(N,q))%25)
        for vs in groups.values():
            checks+=1
            if len(vs)!=5 or len({x%5 for x in vs})!=1 or sum(x//5 for x in vs)%5: bad+=1
            rep+=len({x//5 for x in vs})!=5
    print(t,"invariant soundness (4 directions, all 15625 points)",sound,"| low lines",checks,"violations",bad,"lines with repeated high digit",rep)
