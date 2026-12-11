"""Independent spot checks of numeric claims in PAPER.md / OEIS_SUBMISSION.txt (final review)."""
from itertools import product, combinations
from fractions import Fraction
M=lambda j:(3**j-1)//2
# 1. H_d recurrence
H={3:4,4:14}
for d in range(5,13):
    m=d-1; H[d]=M(m)+min(M(m-2),3*(H[d-1]+1)-1-M(m),(M(m)-2**m-m-1)//(m-1))
print('H_d', [H[d] for d in range(3,13)])
assert [H[d] for d in range(3,13)]==[4,14,44,134,404,1214,3644,10934,32689,97224]
for d in range(3,41):
    if d>=5:
        m=d-1; H[d]=M(m)+min(M(m-2),3*(H[d-1]+1)-1-M(m),(M(m)-2**m-m-1)//(m-1))
    assert M(d-1)<=H[d]<=M(d)-2, d
    assert H[d]+1<=15*3**(d-4) if d>=4 else True
    if d>=4: assert 2*3**(d-2)>15*3**(d-4)-1 and 5*5**(d-3)>15*3**(d-4)-1 and 4**(d-2)>15*3**(d-4)-1
print('sandwich M_{d-1}<=H_d<=M_d-2 and small-prime/even reductions hold for d<=40')
# 2. attack relation
def dirs(d): return [v for v in product((-1,0,1),repeat=d) if any(v)]
def attacks(a,b,n):
    diff=[(x-y)%n for x,y in zip(a,b)]
    return any(all((t*vi-di)%n==0 for vi,di in zip(v,diff)) for t in range(1,n) for v in dirs(len(a)))
def indep(S,n): return all(not attacks(a,b,n) for a,b in combinations(S,2))
S4=[(0,0,0),(0,1,2),(1,2,0),(1,3,2)]; assert indep(S4,4); print('OEIS n=4 example independent')
P11=[(x,y,(2*x+4*y)%11) for x in range(11) for y in range(11)]
assert all((2*v[0]+4*v[1]-v[2])%11 for v in dirs(3)); print('OEIS n=11 plane z=2x+4y valid (slope test), 121 points')
# n=3,2 cliques; n=1
assert all(attacks(a,b,3) for a,b in combinations(list(product(range(3),repeat=3)),2)); print('Q3(3)=1 clique ok')
assert all(attacks(a,b,2) for a,b in combinations(list(product(range(2),repeat=3)),2)); print('Q3(2)=1 clique ok')
# 3. Appendix D T sets
T5=[(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)]; assert indep(T5,5)
T7=[(t,2*t%7,0) for t in range(7)]; assert indep(T7,7); print('Appendix D T sets independent (|T|=7)')
for p,m,exp in [(5,11,18),(5,13,72),(7,11,84),(7,13,42)]:
    r=m*m%p; assert r*(p*p-7)==exp and 13*(p*m)**2 in (39325,54925,77077,107653)
print('Appendix D deficits 18/72/84/42 and line counts consistent')
# 4. Theorem 5 thresholds (d=3)
def minh(p,r):
    h=0
    while not (h*h+(1-Fraction(2*r,p))*h>=p*r*(p-r)): h+=1
    return h
print('Thm5 p=5:',{r:minh(5,r) for r in (1,4)},' p=7:',{r:minh(7,r) for r in (1,2,4)})
assert minh(5,1)==minh(5,4)==5 and [minh(7,r) for r in (1,2,4)]==[7,9,10] and 25%7==4 and 35**2-10==1215
# 5. Order-25 slope-two construction: 21 orbits, 8 injectivity tests
pairs=[(1,10),(2,16),(3,22),(5,11),(6,1),(7,19),(8,15),(9,8),(10,23),(11,3),(12,12),(14,7),(15,0),(17,20),(18,4),(19,9),(20,24),(21,17),(22,13),(23,6),(24,21)]
assert len(pairs)==21 and len({x for x,b in pairs})==21
for s in range(-3,4): assert len({(b-s*x)%25 for x,b in pairs})==21
# physical check of the 525 set
pts=[(x,y,(b+2*y)%25) for x,b in pairs for y in range(25)]
occ=set(pts); bad=0
for q in pts:
    for v in dirs(3):
        for t in range(1,25):
            if tuple((qi+t*vi)%25 for qi,vi in zip(q,v)) in occ: bad+=1
assert bad==0 and len(pts)==525; print('order-25 construction: 525 points, physically independent')
low=set(((x%5),(b%5)) for x,b in pairs); miss=sorted(set(product(range(5),repeat=2))-low)
print('missing low pairs',miss); assert miss==[(0,2),(1,4),(3,3),(4,0)]
# 6. Appendix A h* row and corollary numbers
Q={2:1,3:1,4:4,5:7,6:8,7:19,8:28,9:27,10:52}
print('h*(3,n):',[n*n-Q[n]-1 for n in range(2,11)]); assert [n*n-Q[n]-1 for n in range(2,11)]==[2,7,11,17,27,29,35,53,47]
assert 625-5==620 and 2401-5==2396 and [p*k for p,k in ((11,24),(13,48),(17,120))]==[264,624,2040]
assert [p*p-p for p in (11,13,17)]==[110,156,272] and [p*p-12 for p in (11,13,17)]==[109,157,277]
# 7. |W| inequality, 1<=s<=25
assert all(Fraction(169*s,4*s+9)>=s+12 for s in range(1,26)); print('|W|>=s+12 holds for 1<=s<=25')
# 8. Lovasz bound d=5
print('floor(5^(5/2))=',int(5**2.5))
# 9. order-5 periods: admissible subgroups = 18 = 31-13; blockable count max 4
from math import gcd
def lengths(t): return {min(c%5,(-c)%5) for c in t if c%5}
proj=set()
for t in product(range(5),repeat=3):
    if any(t):
        k=next(c for c in t if c); inv=pow(k,-1,5); proj.add(tuple(c*inv%5 for c in t))
adm=[t for t in proj if lengths(t)=={1,2}]; print('projective points',len(proj),'admissible',len(adm)); assert len(proj)==31 and len(adm)==18
mx=0
for t in product(range(5),repeat=3):
    if lengths(t)!={1,2} or t[2]%5==0: continue
    c=sum(1 for a in (-1,0,1) for b in (-1,0,1) if (t[0]-a*t[2])%5 and ((t[1]-b*t[2])-2*(t[0]-a*t[2]))%5*((t[1]-b*t[2])+2*(t[0]-a*t[2]))%5==0)
    mx=max(mx,c)
print('max blockable directions (order-5 periods):',mx); assert mx==4
print('ALL SPOT CHECKS PASS')
