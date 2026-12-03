"""Rational certificates for the Fourier estimates in PROOF.md (stdlib only)."""

from fractions import Fraction as F
from math import isqrt


# Cells have width 2/128. A padding of 4/128 encloses rounding i/s
# upwards from a point of its integration cell, for every s >= 32.
DEN = 128
STEP = 2
PAD = 4
END = 32 * DEN
Q = 1 << 80
H = 32
N = 513


def ceil(x):
    return -((-x.numerator) // x.denominator)


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def weights():
    """Enclose Q*v(k/128) using alternating Taylor bounds on exp(-1/128)."""
    x = F(1, DEN)
    above = 1 - x + x**2 / 2
    below = above - x**3 / 6
    lo = hi = Q
    vlo, vhi = [], []
    for _ in range(END + PAD + 1):
        # q/(1+q)^2 is increasing for 0 <= q <= 1.
        vlo.append((lo*Q**2) // (Q+lo)**2)
        vhi.append(ceil(F(hi*Q**2, (Q+hi)**2)))
        lo = (lo * below.numerator) // below.denominator
        hi = (hi * above.numerator + above.denominator-1) // above.denominator
    return vlo, vhi


def cases():
    # (scale equals n, lower and upper endpoints of n/s, lower bound on s)
    yield True, F(1), F(1), N
    for d in (1, 2, 4, 8, 16):
        endpoints = [F(j*d,8) for j in range(8,17)]
        for a, b in zip(endpoints, endpoints[1:]):
            yield False, a, b, max(H, int(N / b))
    yield False, F(32), None, H


def row_width(left, right, cutoffs):
    """Sum the covered cell widths in units of 1/128."""
    return sum(max(0, min(right, end)-left) for end in cutoffs)


def moment_bounds(case, tables):
    short, a, b, _ = case
    vlo, vhi = tables
    low_ends = [DEN*a/d-PAD for d in (1, 2, 4, 8)]
    up_ends = [DEN*b/d if b is not None else END for d in (1, 2, 4, 8)]
    # These particular endpoints lie on the fine grid.
    require(all(int(v) == v for v in low_ends+up_ends), "row endpoints")
    low_ends, up_ends = list(map(int,low_ends)), list(map(int,up_ends))
    lower0 = 0
    lower2 = [0]
    upper = [0]*5
    for left in range(0, END, STEP):
        right = left+STEP
        wlo = row_width(left, right, low_ends)*vlo[right+PAD]
        whi = row_width(left, right, up_ends)*(Q//4 if short else vhi[left])
        lower0 += wlo
        lower2.append(lower2[-1]+wlo*left**2)
        for p in (2, 3, 4):
            upper[p] += whi*(right+PAD)**p
    B = F(lower0, Q*DEN)
    A = [F(s, Q*DEN**3) for s in lower2]
    # Section 4 of the proof bounds all omitted upper integrals by 1/10000.
    upper = {p: F(upper[p], Q*DEN**(p+1)) + F(1,10000) for p in (2,3,4)}
    return B, A, upper


def exp_upper(x):
    """e**(-x) <= 2**(-floor(10*x/7)) since exp(7/10)>2."""
    require(x >= 0, "exponential argument")
    return F(1, 1 << int(10*x/7))


def power_three_halves_upper(x):
    """x*(floor(64*sqrt(x))+1)/64, a rational upper bound."""
    return x * (isqrt(int(64**2*x)) + 1) / 64


def verify_case(case, tables):
    short, low, high, m = case
    B, partial, U = moment_bounds(case, tables)
    A = partial[-1]
    require(A*m**3 >= 100, "variance")
    require(9*U[3]**2 <= A**3*m, "third moment")
    require(8*U[4] <= A**2*m, "fourth moment")
    individual = F(1,4) if short else F(9,16)
    if high is not None:
        individual = min(individual, high**2/4)
    require(64*individual <= A*m, "largest individual variance fraction")

    # z0 is rounded down to a multiple of 1/64. ze is rounded up.
    z0 = F(isqrt(int(64**2 * 3*A/U[4])), 64)
    ze = F(ceil(64*4/B), 64)
    require(0 < z0 < ze <= m, "frequency splits")
    require(z0**2 * U[4] <= 3*A and z0**2*A*m >= 9, "Gaussian band")
    require(ze*B >= 4, "Dirichlet band")

    z = z0
    middle = F(0)
    prefactor = power_three_halves_upper(U[2]*m)
    while z < ze:
        end = min(z+F(1,32), ze)
        # All fine-grid cells through this endpoint have i/s <= 2/end.
        available = (2/end - F(PAD,DEN))*DEN/STEP
        require(available >= 0, "negative partial-moment index")
        cells = min(len(partial)-1, int(available))
        bound = max(z**2 * partial[cells] / 3,
                    z**2 * A/2 - end**4*U[4]/24,
                    B-2/z)
        require(bound*m >= 2, "monotone middle-band majorant")
        middle += (end**3-z**3)/3 * prefactor * exp_upper(bound*m)
        z = end

    require(middle < F(1,64), "middle tail")
    require(B*m/2 >= 5, "monotone outer-band majorant")
    outer = 16 * power_three_halves_upper(U[2]*m**3) * exp_upper(B*m/2)
    require(outer < F(1,64), "outer tail")
    print(f"{'n' if short else '1/alpha':>7}  {str(low):>4}  "
          f"{str(high) if high is not None else 'inf':>4}  {m:4}  "
          f"{str(z0):>7}  {str(ze):>7}  {ceil(10**6*middle):5}  {ceil(10**6*outer):5}")


if __name__ == "__main__":
    tables = weights()
    print("  scale   low  high     m       z0       ze  middle*1e6 up  outer*1e6 up")
    for item in cases():
        verify_case(item, tables)
    print("42 parameter boxes: all rational inequalities passed")
