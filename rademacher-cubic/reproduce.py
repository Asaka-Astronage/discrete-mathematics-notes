"""Independent sign enumeration and identity checks for the n=3 reduction."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import gcd, isqrt


def sign_total(weights):
    return sum(abs(sum(x * e for x, e in zip(weights, signs))) ** 3
               for signs in product((-1, 1), repeat=len(weights)))


def check_polynomial_identities():
    # Each identity here has degree at most four in each of a,b,c.
    # Five distinct values for each variable certify the polynomial identity
    # on R^3, including points outside the sign chamber where it is applied.
    for a,b,c in product(range(5),repeat=3):
        d=a*a+b*b+c*c
        s=a+b+c
        r=a*b*c
        triangle_sum=s**3+(a+b-c)**3+(a-b+c)**3+(-a+b+c)**3
        dominant_sum=sum((a+i*b+j*c)**3 for i,j in product((-1,1),repeat=2))
        assert triangle_sum==2*(s**3-12*r)
        assert dominant_sum==4*a*(3*d-2*a*a)
        assert 2*(a**4+b**4+c**4)==2*d*d-(s*s-d)**2+8*s*r
        assert 2*(a-b)*(a-c)==6*a*a-4*s*a+s*s-d
    # The two polynomial factors of the derivative after multiplying by
    # (2+z^2)^3 have degree at most five. Six exact evaluations suffice.
    for z in map(Fraction,range(6)):
        d=2+z*z
        numerator=4+3*z*z+z**3/2
        derivative=6*z+3*z*z/2
        assert d*derivative-3*z*numerator==3*z*z*(1-z)
        assert d*4*z**3-4*z*(2+z**4)==-8*z*(1-z)*(1+z)
    print("n=3: exact polynomial identities for both chambers and the derivative passed")


def check():
    check_polynomial_identities()
    assert sign_total((1, 1, 0)) == 32
    assert sign_total((1, 1, 1)) == 60
    # Exact linear forms in sqrt(2),sqrt(3) after multiplying the gap by 6.
    delta = Fraction(2, 2**2) - Fraction(1, 3)
    assert Fraction(sign_total((1,1,1)), 8 * 3**2) == 5 * delta
    assert Fraction(sign_total((1,1,0)), 8 * 2**2) == 6 * delta
    scale = 1 << 80
    def root(x):
        return isqrt(x * scale**2)
    lo = 5*root(3) - 6*(root(2)+1)
    hi = 5*(root(3)+1) - 6*root(2)
    assert 0 < lo <= hi and 5*hi < scale
    checked = 0
    for c, b, a in combinations_with_replacement(range(65), 3):
        if gcd(gcd(a, b), c) != 1:
            continue
        total = sign_total((a, b, c))
        s, r, d = a+b+c, a*b*c, a*a+b*b+c*c
        w = a**4+b**4+c**4
        if a >= b+c:
            assert total == 8*a*(3*d-2*a*a)
        if a <= b+c:
            assert total == 4*(s**3-12*r)
            assert 2*w == 2*d*d - (s*s-d)**2 + 8*s*r
        # Multiply RHS minus LHS by 72*d^2. The radical lower bound
        # suffices except at the two equality tuples, treated symbolically.
        diff = 60 * d*d * root(3) - 9*total*(root(d)+1) - 24*(3*w-d*d)*hi
        if (a,b,c) not in ((1,1,1),(1,1,0)):
            assert diff > 0, (a,b,c)
        checked += 1
    print(f"n=3: {checked} primitive unordered triples, max <= 64; exact checks passed")


if __name__ == "__main__":
    check()
