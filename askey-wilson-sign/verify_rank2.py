"""Check the subtraction-free pair expansion (9)–(11) against raw recurrence (3.1)."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod


def positive_formula(A,C,q):
    @lru_cache(None)
    def qint(k):
        if q==1:
            return k
        if isinstance(q,int):
            return (q**k-1)//(q-1)
        return (1-q**k)/(1-q)
    @lru_cache(None)
    def f(k):
        return qint(k)*(1+A*q**(k-1))

    @lru_cache(None)
    def indices(i,l,b):
        return (set(range(1,2*(i-l),2)) | set(range(2*(i-l)+2,2*i+1,2))
                | set(range(2*i+3,2*b,2)))
    def pair(i,j,l,b,E):
        if j<l:
            return 0
        if i<l:
            s=indices(j,l,b)
            assert E+1 in s
            return (1+A*q**(4*j+1-2*l))*qint(E+1)*prod(f(k) for k in s-{E+1})
        si,sj=indices(i,l,b),indices(j,l,b)
        if i==j:
            return prod(f(k) for k in si)
        common=si&sj
        assert {E+1-k for k in si-common}==sj-common
        base=prod(f(k) for k in common)
        # W_i = leading_i + (1+A*q^E)*remaining_i, likewise for W_j.
        leading=[base,base]
        remaining=[0,0]
        for k in sorted(si-common):
            other=E+1-k
            low=min(k,other)
            for side,actual in enumerate((k,other)):
                power=actual-low
                remaining[side]=remaining[side]*f(actual)+leading[side]*qint(power)
                leading[side]*=q**power*f(low)
        delta=2*(j-i)
        assert leading[0]==q**delta*leading[1]
        return ((1+q**delta)*leading[1]+(1+A*q**(E-delta))*remaining[0]
                +(1+A*q**(E+delta))*remaining[1])

    def value(a,b):
        e=2*a+2*b-1
        total=0
        for l in range(b):
            v=sum(pair(i,a+b-1-i,l,b,e-2*l) for i in range(a,(a+b-1)//2+1))
            total+=v*prod(1+C*q**(2*k) for k in range(b) if k!=l)
        return total*prod(f(2*k+1)*(1+C*q**(2*k)) for k in range(a))
    return value


def verify(A,C,q,limit):
    A,C,q=map(F,(A,C,q))
    positive=positive_formula(A,C,q)
    def D(e):
        return 1-A*C*q**e
    # Compute x^0,x^1,x^2 coefficients from the original recurrence.
    pol=[[F(1),F(0),F(0)],[F(0),F(1),F(0)]]
    for j in range(1,2*limit):
        bj=(1-q**j)/(1-q)*(1+A*q**(j-1))*(1+C*q**(j-1))/D(2*j-1)
        if j>1:
            bj*=D(j-2)/D(2*j-3)
        pol.append([v-bj*w for v,w in zip([0]+pol[-1][:2],pol[-2])])
    count=0
    for b in range(1,limit+1):
        for a in range(b):
            denom=prod(D(r+s-1) for r in (2*a,2*b) for s in range(0,r,2) if s not in (2*a,2*b))
            raw=pol[2*a][0]*pol[2*b][2]-pol[2*a][2]*pol[2*b][0]
            assert positive(a,b)==(-1)**(a+b-1)*denom*raw, (a,b,A,C,q)
            count+=1
    return count


def formal_check(limit):
    from search import HALF, RADIX, flag
    pairs=0
    for b in range(1,limit+1):
        for a in range(b):
            d=a+b-1
            pol=flag((2*a,2*b),0)[0].p
            # Both expressions have degree at most d separately in A and C.
            # Positive construction's q=1 value bounds each q coefficient.
            assert positive_formula(d+1,d+1,1)(a,b)<HALF
            assert pol.bound*(d+1)**(2*d)<HALF
            for A in range(1,d+2):
                for C in range(1,d+2):
                    reference=sum(v*A**i*C**j for (i,j),v in pol.data.items())
                    assert positive_formula(A,C,RADIX)(a,b)==(-1)**d*reference
            pairs+=1
    return pairs


if __name__=='__main__':
    for A,C,q in [(2,3,F(2)),(2,3,F(1,2)),(F(2,5),F(4,3),F(2,3))]:
        print(f"A={A} C={C} q={q} pairs={verify(A,C,q,12)}",flush=True)
    print(f"three_variable_polynomial_identities={formal_check(7)}",flush=True)
