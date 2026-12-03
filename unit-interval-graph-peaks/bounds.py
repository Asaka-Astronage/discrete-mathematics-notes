"""Rational interval certificates for the analytic inequalities in PROOF.md."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial


UNIT = 1 << 90


class I:
    """Closed dyadic intervals; constructor takes scaled integer endpoints."""

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    @classmethod
    def rational(cls, a, b=None):
        a, b = F(a), F(a if b is None else b)
        return cls(a.numerator * UNIT // a.denominator,
                   -((-b.numerator * UNIT) // b.denominator))

    def __add__(self, other):
        if isinstance(other, int):
            return I(self.lo + other * UNIT, self.hi + other * UNIT)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return I(min(a, b), max(a, b))
        p = (self.lo * other.lo, self.lo * other.hi,
             self.hi * other.lo, self.hi * other.hi)
        return I(min(p) // UNIT, -((-max(p)) // UNIT))

    __rmul__ = __mul__

    def divide_by(self, k):
        assert isinstance(k, int) and k > 0
        return I(self.lo // k, -((-self.hi) // k))

    def exp(self):
        return I(exp_at(self.lo).lo, exp_at(self.hi).hi)


@lru_cache(maxsize=8192)
def exp_at(x):
    if x <= -100 * UNIT:
        return I(0, 1)  # e^100 > 2^90
    assert x <= 100 * UNIT
    y = I(x, x).divide_by(1024)
    val = I.rational(1)
    for k in range(18, 0, -1):
        val = 1 + (y*val).divide_by(k)
    # |y|<1/8; exp(|y|)*|y|^19/19! < 2^-90.
    val += I(-1, 1)
    for _ in range(10):
        val *= val
    return val


def neg_log_coefficients(series):
    """[y^l] -log(series), from series * (-log(series))' = -series'."""
    coeff = [F(0)]
    for l in range(1, len(series)):
        product = sum((i * coeff[i] * series[l - i] for i in range(1, l)), F(0))
        coeff.append(-series[l] - product / l)
    return coeff


ORDER = 16
cos_series = [F(1)] + [F(2 * (-1)**l, 3 * factorial(2*l))
                        for l in range(1, ORDER + 1)]
sinc_series = [F((-1)**l, factorial(2*l + 1)) for l in range(ORDER + 1)]
B = [I.rational(x) for x in neg_log_coefficients(cos_series)]
C = [2*x for x in neg_log_coefficients(sinc_series)]
SINC = {s: [I.rational(c * F(s, 2)**(2*l)) for l, c in enumerate(C)]
        for s in (1, 2)}


def spectral_box(zlo, zhi, xlo, xhi, s):
    """z=L*pi^2/(3r^2), x=pi^2/r^2, with only 0<=x<=3z/16000 needed."""
    z, x = I.rational(zlo, zhi), I.rational(xlo, xhi)
    sums = [I.rational(0) for _ in range(3)]
    truncation = I.rational(0, F(1, 10**12))
    for j in range(1, 8):
        jj = j*j
        y = x * jj
        powers = I.rational(1)
        exponent = -(jj-1) * z
        moments = [I.rational(0) for _ in range(3)]
        for l in range(1, ORDER + 1):
            level = powers * (3*jj*z*B[l] + y*SINC[s][l])
            # L*b_1*y = j^2*z is canceled exactly in the exponential.
            exponent -= y*SINC[s][1] if l == 1 else level
            for i in range(3):
                moments[i] += (2*l)**(i+1) * level
            powers *= y
        u, v, w = [t + truncation for t in moments]
        u -= 3
        weight = jj * (exponent - truncation).exp()
        sums[0] += weight*u
        sums[1] += weight*(u*u-v)
        sums[2] += weight*(u*u*u-3*u*v+w)
    # Omitted positive modes and the entire negative spectrum.
    error = I.rational(-F(1, 10**12), F(1, 10**12))
    a, b, c = [v + error for v in sums]
    det = b*b+a*b-a*a-a*c
    return a.lo > 0 and det.lo > 0


def compact_spectrum():
    for s in (1, 2):
        # Small rectangles: the L lower bound also bounds x in each z-slice.
        pending = []
        edges = [F(6, 5)] + [F(j, 4) for j in range(5, 101)]
        for lower, upper in zip(edges, edges[1:]):
            pending.append((lower, upper, F(0), 3*upper/16000, 0))
        passed = 0
        depth_max = 0
        while pending:
            lo, hi, xl, xh, depth = pending.pop()
            if spectral_box(lo, hi, xl, xh, s):
                passed += 1
                depth_max = max(depth_max, depth)
                continue
            if depth >= 28:
                raise ArithmeticError(("unresolved spectral box", s, lo, hi, xl, xh))
            # z has the stronger effect on the first few angular frequencies.
            if hi-lo >= 8*(xh-xl):
                mid = (hi+lo)/2
                pending.extend(((lo, mid, xl, xh, depth+1),
                                (mid, hi, xl, xh, depth+1)))
            else:
                mid = (xl+xh)/2
                pending.extend(((lo, hi, xl, mid, depth+1),
                                (lo, hi, mid, xh, depth+1)))
        print(f"s={s} compact spectral domain passed: {passed} rectangles, "
              f"max subdivision depth {depth_max}", flush=True)


def spectral_tails():
    # Positive-mode derivative bounds at the worst (first omitted) index.
    # e^u >= (27/10)^floor(u) for u>=0. Subsequent terms have ratio < 1/2.
    for j, z, shift, toler in ((8, F(6, 5), F(1), F(1, 10**14)),
                              (2, F(25), F(7, 5), F(1, 10000))):
        exponent = (F(99, 100)*j*j-shift)*z
        upper = 2*10**5*j*j*(1+3*z*j*j)**3 / F(27, 10)**int(exponent)
        assert upper < toler
        ratio = F(j+1, j)**8 / F(27, 10)**int(F(99, 100)*z*(2*j+1))
        assert ratio < F(1, 2)
    # Power-series tail, after l=16.
    assert F(2*16000*17**2, 16**16) < F(1, 10**12)
    print("Spectral truncation bounds passed", flush=True)


def gaussian_moment(power, rate):
    """Upper bound for integral |w|^power exp(-rate*w^2) dw / sqrt(2*pi)."""
    # pi>25/8 and 1/sqrt(2*pi)<2/5. Upper bounds for M_0.
    even = {F(1, 2): F(1), F(49, 100): F(51, 50),
            F(1, 3): F(5, 4), F(1, 6): F(7, 4)}
    assert 2*rate*even[rate]**2 >= 1
    m = even[rate] if power % 2 == 0 else F(2, 5)/rate
    for p in range(power % 2, power, 2):
        m *= (p+1)/(2*rate)
    return m


def tilted_parameter_bounds():
    assert I.rational(1).exp().lo > I.rational(F(27, 10)).hi
    for t, lower, upper, variance in (
        (F(1, 10), F(1105, 1000), F(1106, 1000), F(66, 100)),
        (F(13, 10), F(3669, 1000), F(3670, 1000), F(32, 100)),
    ):
        enclos = I.rational(t).exp()
        assert F(enclos.lo, UNIT) > lower and F(enclos.hi, UNIT) < upper
        assert lower*(lower**2+4*lower+1) > variance*(upper**2+upper+1)**2
    large_lo, large_hi = F(3669, 1000), F(3670, 1000)
    denominator = large_hi**2 + large_hi + 1
    assert large_lo**2-1 > F(667, 1000)*denominator
    assert 5*large_lo > denominator  # p_0(t)>1/5 throughout
    assert F(14, 1000)**2*F(32, 100)*16000 > 1
    assert (F(26, 100)*F(32, 10))**2*F(66, 100) > F(2, 3)**2
    # At L=16000 the |u|>=1 tail is bounded above by this rational
    # expression using sqrt(16000)<127. The tail bound decreases thereafter.
    assert 8*127*(4*127)**2*(1+2*127)**3 * 1000 < F(27, 10)**960


def fourier_bounds():
    # All displayed terminating decimals in the proof are rational.
    n_min, eta, b = 16000, F(26, 100), F(14, 1000)
    def weighted(p, d, rate):
        return sum(comb(d, j)*eta**j*gaussian_moment(p+j, rate)
                   for j in range(d+1))

    char = b/3*weighted(5, 3, F(49, 100)) + weighted(6, 3, F(49, 100))/(8*n_min)
    amp = 3*eta*b*weighted(4, 2, F(1, 2))
    cosine = b*b/3*weighted(4, 3, F(1, 2))
    assert char < F(15, 100) and amp < F(9, 100) and cosine < F(1, 1000)
    # For |w|>8 weaken exp(-w^2/3) to exp(-64/6) exp(-w^2/6).
    # e^(64/6) > e^10 > (27/10)^10.
    tail = weighted(2, 3, F(1, 6)) / F(27, 10)**10
    assert tail < F(2, 1000)
    assert weighted(0, 3, F(1, 3)) + F(1, 1000) < 3
    assert weighted(2, 3, F(1, 3)) + F(1, 1000) < 7
    # Reference Gaussian and actual integrals each have a tail outside [-8,8].
    lower = 1-9*eta**2-char-amp-cosine-2*tail-F(1,1000)
    assert lower > F(13, 100)
    assert 9*(3*14+7)/F(27, 10)**12 < F(1, 100)
    print("Fourier estimates passed: first image > 13/100; "
          "all higher images together < 1/100", flush=True)


if __name__ == "__main__":
    spectral_tails()
    compact_spectrum()
    tilted_parameter_bounds()
    fourier_bounds()
