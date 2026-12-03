"""Check the denominator, sign, reciprocity and q=±1 identities in the author box."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod

from search import digits, flag
from slices import denominator


@lru_cache(None)
def block(rows, p):
    if not rows:
        return
    rational, _ = flag(rows,p)
    exponents = sorted(denominator(rows))
    assert sorted(rational.den.elements()) == exponents
    d = len(exponents)
    E = sum(exponents)-d
    coeff = {(a,c,k):(-1)**d*n for (a,c),v in rational.p.data.items()
             for k,n in enumerate(digits(v)) if n}
    assert coeff and min(coeff.values())>0
    assert coeff == {(d-a,d-c,E-k):v for (a,c,k),v in coeff.items()}
    u = [r//2 for r in rows]
    vandermonde = prod(u[j]-u[i] for j in range(len(rows)) for i in range(j))
    J, rem = divmod(vandermonde,prod(factorial(i) for i in range(len(rows))))
    assert rem==0
    H = J*prod(2*v+2*p-1 for i,last in enumerate(u) for v in range(i+1,last+1))
    even_and_odd = defaultdict(lambda:[0,0])
    for (a,c,k),value in coeff.items():
        even_and_odd[a,c][k%2] += value
    for a in range(d+1):
        for c in range(d+1):
            a0,a1 = even_and_odd[a,c]
            multiplicity=comb(d,a)*comb(d,c)
            assert a0+a1==H*multiplicity and a0-a1==J*multiplicity
    return H


def check_shape(rows,n):
    parts = [r-i for i,r in reversed(tuple(enumerate(rows)))]
    even = tuple(r for r in rows if r%2==0)
    if len(even)!=(n+1)//2:
        return False
    odd = tuple(r for r in rows if r%2)
    H = (block(even,0) or 1)*(block(odd,1) or 1)
    height = [sum(length>j for length in parts) for j in range(parts[0])]
    hooks, exponents, contents = [], [], []
    for i,length in enumerate(parts):
        for j in range(length):
            hook=length+height[j]-i-j-1
            contents.append(n+j-i)
            if hook%2==0:
                hooks.append(hook)
                exponents.append(2*n-2-i+j+length-height[j])
    assert H*prod(hooks)==prod(contents)
    assert sorted(exponents)==sorted(denominator(even)+denominator(odd))
    shuffle=sum(r>s for r in even for s in odd)
    shuffle+=sum(r>s for r in range(0,n,2) for s in range(1,n,2))
    assert (sum(parts[1::2])-shuffle)%2==0
    return True


if __name__=='__main__':
    checked=nonzero=0
    for n in range(1,7):
        for rows in combinations(range(n+6),n):
            checked+=1
            nonzero+=check_shape(rows,n)
    print(f"checked={checked} nonzero={nonzero} distinct_parity_blocks={block.cache_info().misses}")
