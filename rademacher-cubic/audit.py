"""Independent checks of conditional expansions and the rational constants in PROOF.md."""
from fractions import Fraction as Q
from collections import Counter
from math import comb, isqrt
from random import Random


def distribution(h):
    law=Counter({(0,0):1})
    for x in h:
        out=Counter()
        for (r,y),c in law.items():
            out[r+1,y+x]+=c
            out[r-1,y-x]+=c
        law=out
    return law


def check_layers(h, base, z):
    # Integer bulk coefficients base+h_i, last coefficient z.  Divide all
    # amplitudes by base in the identities. The probability sums stay integer.
    m=len(h)
    d=distribution(h)
    k=comb(m,m//2)
    assert sum(h)==0
    v=sum(x*x for x in h)
    t3=sum(x**3 for x in h)
    t4=sum(x**4 for x in h)
    t6=sum(x**6 for x in h)
    h0=2*m*m*base**3+3*m*base*z*z+z**3
    bulk_moment=0
    remainder2=0
    layers=Counter()
    central4=0
    for (r,y),c in d.items():
        bulk_moment+=c*(abs(base*r+y+z)**3+abs(base*r+y-z)**3)
        if r==0:
            remainder2+=2*c*max(0,abs(y)-z)**3
            central4+=c*y**4
        else:
            opp=-(1 if r>0 else -1)*y-base*abs(r)
            remainder2+=2*c*(max(0,opp-z)**3+max(0,opp+z)**3)
        layers[r]+=c*y**6
    explicit=2*k*(h0+Q(3*m*((m-2)*base+z)*v-2*m*t3,m-1))
    assert bulk_moment==explicit+remainder2
    den=(m-1)*(m-3)
    assert central4==k*(3*(1+Q(2,m-1)+Q(3,den))*v**2
                         -(2+Q(8,m-1)+Q(18,den))*t4)
    rows=[(16,-30,0,15),(-136,150,40,-45),(240,-210,-80,45),(-120,90,40,-15)]
    vals=[t6,v*t4,t3*t3,v**3]
    b=[sum(x*y for x,y in zip(coef,vals)) for coef in rows]
    for r,actual in layers.items():
        plus=(m+r)//2
        # Fourier coefficient of the indicator of T=r, for a fixed s-set,
        # multiplied by 2^m. Count its + coordinates directly.
        def kr(s):
            return sum((-1)**(s-j)*comb(s,j)*comb(m-s,plus-j)
                       for j in range(s+1) if 0<=plus-j<=m-s)
        assert actual==sum(coeff*kr(2*j) for j,coeff in enumerate(b))
        if m>=12:
            assert actual<=46*k*v**3


def exact_constants():
    # Machine-independent enclosures, using Machin's and the atanh series.
    def atan_bounds(x, n):
        s=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
        t=(-1)**n*x**(2*n+1)/(2*n+1)
        return min(s,s+t),max(s,s+t)
    a,b=atan_bounds(Q(1,5),10)
    c,d=atan_bounds(Q(1,239),4)
    pil,pih=16*a-4*d,16*b-4*c
    l2=sum(2*Q(1,3)**(2*j+1)/(2*j+1) for j in range(12))
    l2h=l2+2*Q(1,3)**25/(25*(1-Q(1,9)))
    assert Q(314159,100000)<pil<pih<Q(314160,100000)
    assert Q(69314,100000)<l2<l2h<Q(69315,100000)
    assert pil**2/12-Q(1,2) > Q(3,2)*(l2h-Q(1,2))
    assert 2/pih*(pil**2/12-Q(1,2)-(l2h-Q(1,2))**2)>Q(1815,10000)
    scale=10**20
    def root(n):
        return Q(isqrt(n*scale**2),scale)
    assert 5*(root(3)+Q(1,scale))-6*root(2)<Q(7,40)
    assert Q(924,4096)*(root(13)+Q(1,scale))*(Q(1,4)+Q(1,39))<Q(9,40)
    assert Q(924,4096)*root(12)>Q(7,9)
    for s,floor_f,claimed in [(Q(13,7),Q(127,100),Q(1,5)),
                              (Q(13,4),Q(7,5),Q(3,10)),
                              (Q(11,2),Q(3,2),Q(7,20))]:
        assert floor_f/2*(Q(1,2)-1/(2*s*s)-1/(16*s))>claimed


def check_strips():
    a=Q(0)
    # Upper z endpoint, upper u bound (hundredths); lower bounds times 10000.
    rows=[(6,63,2,523),(10,61,112,38),(12,59,77,116),(14,59,138,251),
          (19,60,146,141),(27,61,87,505),(37,63,146,54),(45,63,188,102),
          (54,64,104,120),(64,65,88,171),(77,66,30,112),(96,67,200,88),
          (100,61,424,3134)]
    for end,height,exclusion,gain in rows:
        b,t=Q(end,100),Q(height,100)
        assert a<b and 0<t*t<Q(3,2)
        g=((1+a)**2*t**2-t**4/12+Q(12,13)*(1-b*b)**2
           -Q(13,10)*(1+max(0,t*t-1+b*b)/13)**2)
        e=Q(9,20)*t*t-2*t
        if a:
            e=max(e,min(0,Q(9,20)-Q(48,125)/a)*t*t)
        lower=(3*(1-b)+Q(3,2)*b*b-Q(91,100)-Q(11,10)*min(1-a,t)+e
               -Q(46,32)*t**4*(1/(2-b)**3+1/(2+a)**3+Q(7,54)))
        assert (10000*g).__floor__() == exclusion > 0
        assert (10000*lower).__floor__() == gain > 0
        a=b
    assert a==1


if __name__=='__main__':
    check_strips()
    exact_constants()
    rng=Random(60657)
    count=0
    for m in (4,6,8,10,12,14,16,20,32):
        for i in range(12):
            r=[rng.randrange(-4,5) for _ in range(m)]
            h=[m*x-sum(r) for x in r]
            base=1-min(h)+rng.randrange(1,5)*m
            z=rng.randint(0,base+min(h))
            check_layers(h,base,z)
            count+=1
    print("Verified all 13 rational strips, exact constants and",count,"joint sign-sum distributions.")
