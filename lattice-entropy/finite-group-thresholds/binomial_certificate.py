"""Interval comparisons for an explicit competitor on all prime cycles p >= 2053."""
from math import comb
from mpmath import iv


def binomial_entropy(n):
    """Entropy of Binomial(n,1/2), using exact counts and interval logarithms."""
    mass = 2**n
    counts = [comb(n,j) for j in range(n+1)]
    assert sum(counts) == mass
    return iv.log(mass) - sum(c*iv.log(c) for c in counts)/mass


def binary_entropy(p):
    return -p*iv.log(p)-(1-p)*iv.log(1-p)


if __name__ == "__main__":
    iv.dps = 60
    h = binomial_entropy(481)
    k = binomial_entropy(962)-h
    tested = 11*k/9
    gaps = (h/9-tested, (iv.log(2053)-h)/9-tested)
    assert min(gaps) > iv.mpf("0.0001133")
    print("point and uniform gaps:", *(str(v) for v in gaps))
    p = iv.mpf(11)/100
    h = binary_entropy(p)
    k = binary_entropy(2*p*(1-p))-h
    ratio = min(h, iv.log(2)-h)/k
    assert ratio > iv.mpf("2.3411")
    print("one-bit lower bound on the directional constant:", ratio)
