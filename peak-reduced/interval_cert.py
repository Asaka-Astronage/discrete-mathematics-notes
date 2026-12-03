"""Rational interval certificate for the bounded-parameter spectral estimates.

Every endpoint is an integer multiple of 2**-80. All final assertions use
outward-rounded intervals. No transcendental library function is used.
"""
import argparse
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial

S = 1 << 80


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    def __add__(a, b):
        b = val(b)
        return I(a.lo+b.lo, a.hi+b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-val(b))

    def __rsub__(a, b):
        return val(b) + (-a)

    def __mul__(a, b):
        if isinstance(b, int):
            return I(a.lo*b, a.hi*b) if b >= 0 else I(a.hi*b, a.lo*b)
        prods = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return I(min(prods)//S, -((-max(prods))//S))

    __rmul__ = __mul__

    def __truediv__(a, b):
        if isinstance(b, int) and b > 0:
            return I(a.lo//b, -((-a.hi)//b))
        b = val(b)
        if b.lo <= 0:
            raise ArithmeticError("positive denominator required")
        return a * I(S*S//b.hi, -((-S*S)//b.lo))

    def __rtruediv__(a, b):
        return val(b)/a


@lru_cache(maxsize=128)
def integer(k):
    return I(k*S, k*S)


def val(x):
    return x if isinstance(x, I) else integer(x)


def rat(p, q):
    return integer(p)/q


def power(x, k):
    a = integer(1)
    while k:
        if k % 2:
            a = a*x
        k //= 2
        if k:
            x = x*x
    return a


ONE = integer(1)
ERR = I(-1, 1)
# Outside the inner tail of the series we use a much larger error allowance.
JET_ERR = I(-S//10**12, -(-S//10**12))


def polynomial(x, coef):
    v = coef[-1]
    for a in reversed(coef[:-1]):
        v = v*x+a
    return v


def trig_coeff(offset):
    return tuple(rat((-1)**j, factorial(2*j+offset)) for j in range(17))


COS = trig_coeff(0)
SINC = trig_coeff(1)
COSC = trig_coeff(2)  # (1-cos(sqrt(v)))/v
LOG = tuple(rat(1, j+1) for j in range(30))
EXP = tuple(rat((-1)**j, factorial(j)) for j in range(17))


def cos_v(v):
    if v.lo < 0 or v.hi > 4*S:
        raise ArithmeticError("cosine argument bound")
    return polynomial(v, COS)+ERR


def functions(v):
    if v.lo < 0 or v.hi > S:
        raise ArithmeticError("small-argument domain")
    co = polynomial(v, COS)+ERR
    si = polynomial(v, SINC)+ERR
    a = (polynomial(v, COSC)+ERR)*2/3
    z = a*v
    if z.hi > S//4:
        raise ArithmeticError("logarithm remainder domain")
    # Tail of sum z^j/(j+1) from j=30 is < (1/4)^30 * 4/3.
    log_over_v = -a*(polynomial(z, LOG)+I(0, S//(1 << 59)))
    return co, si, log_over_v


@lru_cache(maxsize=32768)
def exp_neg_at(p):
    if p < 0:
        raise ArithmeticError("negative argument of exp_neg_at")
    if p >= 50*S:
        return I(0, S >> 70)  # exp(50)>2^70
    m = 0
    while p > (S << m)//8:
        m += 1
    x = I(p, p)/(1 << m)
    b = polynomial(x, EXP)+ERR
    for _ in range(m):
        b = b*b
    return b


def exp_nonpositive(x):
    if x.hi > 0:
        raise ArithmeticError("positive exponent")
    return I(exp_neg_at(-x.lo).lo, exp_neg_at(-x.hi).hi)


@lru_cache(maxsize=1024)
def spectral_factors(blo, bhi, d):
    beta = I(blo, bhi)
    factors = []
    for k in range(1, 13):
        v = beta*(k*k)
        co, si, rv = functions(v)
        if d == 2:
            co_half, si_half = co, si
        else:
            co_half, si_half, _ = functions(v/4)
        cot = co_half/si_half                # u cot(u)
        csq = ONE/(si_half*si_half)         # u^2 csc^2(u)
        a0 = -1-2*cot
        b0 = 2*cot-2*csq
        c0 = -2*cot+6*csq-4*csq*cot
        lam = 1+2*co
        e1 = 2*si/lam
        raw2 = -2*(si+co)/lam
        e2 = raw2-v*e1*e1
        raw3 = (2*si+6*co-2*v*si)/lam
        e3 = raw3-3*v*e1*raw2+2*v*v*e1*e1*e1
        if k == 1:
            r1, si1 = rv, si_half
        amp = (k*k)*(si_half/si1)*(si_half/si1) if k > 1 else ONE
        factors.append((amp, (k*k)*rv-r1, a0,b0,c0, (k*k)*e1,(k*k)*e2,(k*k)*e3))
    return factors


def space_ok(K, beta, d):
    g1 = g2 = g3 = JET_ERR
    for k, (amp, r, a0,b0,c0, e1,e2,e3) in enumerate(spectral_factors(beta.lo,beta.hi,d),1):
        w = amp*exp_nonpositive(K*r) if k > 1 else ONE
        a, b, c = a0+K*e1, b0+K*e2, c0+K*e3
        a2 = a*a
        g1 = g1+w*a
        g2 = g2+w*(a2+b)
        g3 = g3+w*((a2+3*b)*a+c)
    det = g2*g2+g1*g2-g1*g1-g1*g3
    return g1.lo > 0 and det.lo > 0


def compact():
    # pi^2/(13/8)^2 > 37/10; beta=K/L <= K/20000.
    # Initial rectangles keep their vertical dimension small when K is small.
    counts = []
    for d in (2,1):
        boxes, maxdepth = 0, 0
        stack = []
        endpoints = [rat(37,10), *[integer(i) for i in range(4,101)]]
        for a,b in zip(endpoints,endpoints[1:]):
            stack.append((I(a.lo,b.hi), I(0,(b/20000).hi), 0))
        while stack:
            k,b,depth = stack.pop()
            maxdepth = max(maxdepth,depth)
            if space_ok(k,b,d):
                boxes += 1
                continue
            if depth > 45:
                raise ArithmeticError(("non-certified box", d, k.lo, k.hi,b.lo,b.hi))
            # Subdivide both independent widths as needed. The sensitivity to beta
            # is modest; most useful cuts are along K.
            if k.hi-k.lo > 50*(b.hi-b.lo):
                m = (k.lo+k.hi)//2
                stack.extend(((I(k.lo,m),b,depth+1),(I(m,k.hi),b,depth+1)))
            else:
                m = (b.lo+b.hi)//2
                stack.extend(((k,I(b.lo,m),depth+1),(k,I(m,b.hi),depth+1)))
        counts.append((d,boxes,maxdepth))
    print("compact spectral rectangles (d, leaves, depth):", counts, flush=True)


def small_heights():
    # 3.14159 < pi < 3.14160; see the certificate notes.
    pi = I(rat(314159,100000).lo, rat(314160,100000).hi)
    def eig(h,d):
        x = rat(2*h+2+d,2)
        theta = pi/x
        return 1+2*cos_v(theta*theta)
    for d in (2,1):
        for h in range(1 if d==2 else 2, 9):
            x = rat(2*h+2+d,2)
            lo, mid, hi = [eig(k,d) for k in (h-1,h,h+1)]
            # sin(d*pi/2x) >= d/x for this range.
            whalf = (d*d)/(x*x*x)
            if not (power(ONE/mid,20000)+power(lo/mid,20000)).hi < whalf.lo:
                raise ArithmeticError(("small height lower bound", d,h))
            if not power((lo*hi)/(mid*mid),20000).hi < (whalf*whalf).lo:
                raise ArithmeticError(("small height upper bound", d,h))
    print("fixed small heights: certified", flush=True)


def scalar_bounds():
    """Check rational majorants used for remainders and the Gaussian integral."""
    F = Fraction
    # Machin's identity with consecutive partial sums of the alternating series.
    def atan_bounds(q):
        total = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(8))
        return total, total + F(1, 17*q**17)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert F(314159,100000) < 16*a-4*d <= 16*b-4*c < F(314160,100000)
    assert sum(F(3**j, factorial(j)) for j in range(10)) > 20
    assert sum(F(5,7)**j / factorial(j) for j in range(4)) > 2
    assert F(4**17, factorial(34)) < F(1, S)
    assert F(1, 8**17 * factorial(17)) < F(1, S)
    assert F(4, 3*4**30) < F(1, 2**59)
    # Constants for the collar around each spectral grid point and (13).
    assert F(314159, 100000)**2 > F(37, 10)*F(13, 8)**2
    assert 3**2 * 40**2 < 20000
    c2 = F(8, 5)**2
    assert F(59, 10)*c2 > 15
    assert F(8, 1) / (1-F(4, 20**5)) < 9
    assert 9*43*c2 / 20**5 < F(1, 1000) and F(9, 20**5) < F(1, 1000)
    for K,k,target in ((F(37,10),13,20), (F(100),2,15)):
        exponent = K*(k*k-1)/4
        upper = F(2*10**7*k*k)*(1+K*k*k)**3 / 20**int(exponent//3)
        assert upper < F(1,10**target)
    L = 20000
    assert 10**40 * L**20 * F(3,4)**L < F(1,10**30)
    assert F(L+1,L)**20*F(3,4) < 1

    kappa = F(13,50)
    moments = [F(1), F(4,5)]
    for j in range(10):
        moments.append((j+1)*moments[j])
    inflated = [m*F(51,50)**(j+1) for j,m in enumerate(moments)]

    def moment_bound(p, b, values):
        return sum(comb(b,i)*kappa**i*values[p+i] for i in range(b+1))

    errors = (
        moment_bound(4,3,inflated)/(3*70**2),
        F(2,3*140)*moment_bound(5,3,inflated) + moment_bound(6,3,inflated)/(8*L),
        3*kappa*moment_bound(4,2,moments)/70,
        (moment_bound(0,3,inflated)+moment_bound(2,3,inflated))/1000,
    )
    assert all(e < limit for e,limit in zip(errors, map(lambda n: F(n,1000), (1,154,83,6))))
    def tail(x, g):
        return (x**4+2*x*x/g+2/g**2)/(2*g*20**int(g*x*x//3))
    outer = (tail(8,F(1,3)) + tail(70,F(1,15)))/5
    assert outer < F(1,1000)
    assert 1-9*kappa**2-sum(errors)-outer > F(14,100)
    print("Taylor, spectral-tail, and Gaussian error bounds: certified", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this certificate with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", choices=("small", "compact", "scalars", "all"), default="all", nargs="?")
    part = parser.parse_args().part
    if part in ("scalars","all"):
        scalar_bounds()
    if part in ("small","all"):
        small_heights()
    if part in ("compact","all"):
        compact()
