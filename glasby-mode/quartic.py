"""Check the remaining l=4 cases after the inequalities in QUARTIC.md."""
from collections import Counter
from functools import lru_cache
import json
from fixed_weights import M_CHECKED, exclude_roots, inverse_tolerance, smallest_prime


@lru_cache(maxsize=None)
def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    return out


def run():
    counts = Counter()
    seen = set()
    for D in range(-3000, 3001, 2):
        v = abs(D-1)
        powers = Counter(factor(v))
        powers.update(factor(v*v+16))
        divisors = [1]
        for q, e in powers.items():
            divisors = [a*q**j for a in divisors for j in range(e+1)]
        for a in divisors:
            if a <= 1 or a % 2 == 0:
                continue
            delta_num = 3*(a+1)+D
            delta, rem = divmod(delta_num, 8)
            if rem or not 1 <= delta <= 2*a+1:
                continue
            p = smallest_prime(a)
            root = delta % p
            if root < 2 or pow(root, 4, p) != pow(root-1, 4, p):
                continue
            if (a, root) in seen:
                continue
            seen.add((a, root))
            upper = 200 * (a+1)**2
            if a == 17:  # D=0 is possible only at this weight.
                upper = (1000 * (a+1) * 4 * inverse_tolerance(a, 4))**16
            lower = a*(M_CHECKED+2)//(2*a+1)+1
            if lower <= upper:
                exclude_roots(a, p, 4, [root], lower, upper, counts)
            else:
                counts["excluded_by_row_bound"] += 1
    print(json.dumps(dict(a="all", l=4, m="all >= 2", max_abs_D=3000, counts=counts)))


if __name__ == "__main__":
    run()
