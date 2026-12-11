"""Independent derivation of the four-point trade lemma (Theorem A, Section 2).

Model: A={a_i=(x_i,y_i)}, B={b_i=(x_i,eta_i)} indexed by the common x-values.
 y-lines:    eta_i = y_{Y(i)}
 sum-lines:  x_i+eta_i = x_{S(i)}+y_{S(i)}
 diff-lines: x_i-eta_i = x_{T(i)}-y_{T(i)}
Each row (i,Y(i),S(i),T(i)) must be a permutation of 0..3 (disjointness and 'two lines through a
point meet only there'), each of Y,S,T a permutation: a 4x4 Latin square with first column id.
For each triple we build the integer 8x6 system (x0=y0=0), compute rank and the gcd of maximal
minors (product of invariant factors), and a rational kernel basis; then test the 'square'
identities on the kernel.
"""
import itertools as it
from fractions import Fraction
from math import gcd
from functools import reduce

P4=list(it.permutations(range(4)))
triples=[]
for Y in P4:
    for S in P4:
        for T in P4:
            if all(len({i,Y[i],S[i],T[i]})==4 for i in range(4)):
                triples.append((Y,S,T))
print("Latin triples:",len(triples))

def system(Y,S,T):
    # unknown order: x1,x2,x3,y1,y2,y3 ; x0=y0=0
    def X(i):
        v=[0]*6
        if i: v[i-1]=1
        return v
    def Yv(i):
        v=[0]*6
        if i: v[2+i]=1
        return v
    rows=[]
    for i in range(4):
        # x_i + y_{Y(i)} - x_{S(i)} - y_{S(i)} = 0
        r=[a+b-c-d for a,b,c,d in zip(X(i),Yv(Y[i]),X(S[i]),Yv(S[i]))];rows.append(r)
    for i in range(4):
        r=[a-b-c+d for a,b,c,d in zip(X(i),Yv(Y[i]),X(T[i]),Yv(T[i]))];rows.append(r)
    return rows

def det(M):
    M=[[Fraction(x) for x in r] for r in M];n=len(M);d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None:return 0
        if p!=c:M[c],M[p]=M[p],M[c];d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return int(d)

def rank_and_minor_gcd(M):
    m,k=len(M),len(M[0])
    for r in range(min(m,k),0,-1):
        g=0
        for R in it.combinations(range(m),r):
            for C in it.combinations(range(k),r):
                g=gcd(g,abs(det([[M[i][j] for j in C] for i in R])))
        if g: return r,g
    return 0,0

def nullspace(M):
    M=[[Fraction(x) for x in r] for r in M];m,k=len(M),len(M[0]);piv=[];r=0
    for c in range(k):
        p=next((i for i in range(r,m) if M[i][c]!=0),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r];M[r]=[x/M[r][c] for x in M[r]]
        for i in range(m):
            if i!=r and M[i][c]!=0:
                f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
    free=[c for c in range(k) if c not in piv];basis=[]
    for f in free:
        v=[Fraction(0)]*k;v[f]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        basis.append(v)
    return basis

def points(z):
    x=[0]+list(z[:3]);y=[0]+list(z[3:]);return list(zip(x,y))

def is_square_family(basis):
    """Exists labeling with c_{s1}=-c_{s0}, c_{s2}=J c_{s0}, c_{s3}=-J c_{s0} for all kernel vectors."""
    for s in it.permutations(range(4)):
        ok=True
        for z in basis:
            P=points(z);cx=sum(p[0] for p in P)/4;cy=sum(p[1] for p in P)/4
            c=[(p[0]-cx,p[1]-cy) for p in P]
            u,v=c[s[0]]
            if not(c[s[1]]==(-u,-v) and c[s[2]]==(-v,u) and c[s[3]]==(v,-u)):ok=False;break
        if ok:return s
    return None

# symmetry classes under simultaneous relabeling and S<->T swap (y-reflection)
def canon(tr):
    best=None
    for rho in P4:
        inv=[0]*4
        for i,r in enumerate(rho):inv[r]=i
        conj=lambda s:tuple(rho[s[inv[i]]] for i in range(4))
        Y,S,T=map(conj,tr)
        for cand in ((Y,S,T),(Y,T,S)):
            if best is None or cand<best:best=cand
    return best
classes={}
for tr in triples: classes.setdefault(canon(tr),[]).append(tr)
print("classes under relabel + S/T swap:",sorted(len(v) for v in classes.values()))
for rep,mem in sorted(classes.items()):
    M=system(*rep);r,g=rank_and_minor_gcd(M)
    print("class rep Y,S,T=",rep,"size",len(mem),"rank",r,"gcd of maximal minors",g)
allok=True
for tr in triples:
    M=system(*tr);r,g=rank_and_minor_gcd(M)
    g2=g
    for p in (2,3):
        while g2%p==0:g2//=p
    smooth=(g2==1)
    basis=nullspace(M)
    sq=is_square_family(basis) if basis else "trivial(all points coincide)"
    if not smooth or (basis and sq is None):allok=False
    print(tr,"rank",r,"minor-gcd",g,"{2,3}-smooth",smooth,"kernel dim",len(basis),"square labeling",sq)
print("ALL triples: invariant factors {2,3}-smooth and kernels square or trivial:",allok)
