"""Exact binomial counts for the Beatty graph and a certified entropy increment."""
from collections import Counter
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from math import comb, fsum, gcd, isqrt, log

def entropy_bounds(counts, total):
    """Enclose H = log(total) - sum(count*log(count))/total, in nats."""
    assert sum(counts) == total
    endpoints = []
    for lower in (True, False):
        with localcontext() as ctx:
            ctx.prec = 72
            ctx.rounding = ROUND_CEILING if lower else ROUND_FLOOR
            weighted = D(0)
            for n in counts:
                # Decimal.ln is correctly rounded to nearest; pad by one ulp.
                x = D(n).ln()
                weighted += D(n) * (x.next_plus() if lower else x.next_minus())
            mean = weighted / D(total)
            ctx.rounding = ROUND_FLOOR if lower else ROUND_CEILING
            x = D(total).ln()
            endpoints.append((x.next_minus() if lower else x.next_plus()) - mean)
    return endpoints

def project(a, b, support, weights):
    result = Counter()
    for (x, y), w in zip(support, weights):
        result[a*x + b*y] += w
    return result

def main():
    n = 400
    total = 2**n
    support = [(k, isqrt(2*k*k)) for k in range(n+1)]
    weights = [comb(n,k) for k in range(n+1)]
    sums = Counter()
    for i,(x,y) in enumerate(support):
        for j,(u,v) in enumerate(support[:i+1]):
            sums[x+u,y+v] += weights[i]*weights[j]*(1 if i==j else 2)
    hx = entropy_bounds(weights,total)
    hs = entropy_bounds(sums.values(),total**2)
    lo,hi = D('0.84439454316180826546'),D('0.84439454316180826547')
    with localcontext() as ctx:
        ctx.prec = 72
        ctx.rounding = ROUND_FLOOR
        assert lo < hs[0]-hx[1]
        ctx.rounding = ROUND_CEILING
        assert hs[1]-hx[0] < hi
    print(f"{lo} < H(X+X') - H(X) < {hi} nats")
    directions = set()
    for i,(x,y) in enumerate(support):
        for u,v in support[:i]:
            h = gcd(y-v,x-u)
            directions.add(((y-v)//h, (u-x)//h))
    def entropy(ws):
        return -fsum((w/total)*log(w/total) for w in ws)
    best = min((entropy(project(a,b,support,weights).values()),a,b) for a,b in directions)
    assert len(directions)==480 and best[1:]==(7,-5)
    fiber = [w for (x,y),w in zip(support,weights) if 7*x-5*y==-12]
    print(f'primitive collision directions up to sign: {len(directions)}')
    print(f'minimal projected entropy (floating point): {best[0]:.8f} nats at (7,-5)')
    print(f'conditional entropy H(X|7x-5y): {entropy(weights)-best[0]:.8f} nats')
    print(f'fiber -12: {len(fiber)} points, probability {sum(fiber)/total:.8f}')

if __name__ == '__main__':
    main()
