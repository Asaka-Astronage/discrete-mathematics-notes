"""High-precision parity-defect ratios from integer counts with common denominator."""
from collections import Counter
from decimal import Decimal, localcontext
from itertools import product


def entropy(weights):
    total = Decimal(sum(weights.values()))
    return -sum((Decimal(w)/total) * (Decimal(w)/total).ln() for w in weights.values())


def ratios(digits):
    denominator = 10 ** digits
    counts = [Counter() for _ in range(7)]
    for inputs in product(range(-2, 3), repeat=4):
        i, j, u, v = inputs
        b, d = i-j, u-v
        a, p, q = i+j, b+d, b-d
        w = (denominator-4) ** inputs.count(0)
        for out, key in zip(counts, (i,b,p,q,(p,q),p % 2,(a,b))):
            out[key] += w
    hi, hb, hp, hq, hpq, parity, hab = map(entropy, counts)
    k = hb-hi
    # The signed law is symmetric, so H(a)=H(b).
    odd_b = Counter()
    for x, w in counts[1].items():
        odd_b[x % 2] += w
    delta = 2*hb-hab-entropy(odd_b)
    return delta/k, (hp+hq-hpq-parity)/k


if __name__ == "__main__":
    for digits in (3,5,12,30,80):
        with localcontext() as ctx:
            ctx.prec = digits + 40
            delta, m = ratios(digits)
            print(f"t=1e-{digits}  delta/k={delta:.10f}  m/k={m:.10f}")
