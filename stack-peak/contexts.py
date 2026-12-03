"""Memory-bounded exhaustive certificate. A context is a linear form on forest heights."""
import argparse
from functools import cache
import json
import time
import resource

from matchings import unpack
from profiles import Encoding


def search(n, cutoff, estimate=False, native=False):
    enc = Encoding(n)
    # Off-diagonal terms of the reversed-height dot product need not represent
    # a balanced forest. Up to n binary choices may occur in these digit blocks.
    if not native:
        enc.stride = (n+1)*enc.w
        enc.low = (1 << enc.stride)-1
    states = [set(), {1}]
    for m in range(2, cutoff+1):
        mask = enc.mask(m)
        current = {enc.root(x) & mask for x in states[-1]}
        for i in range(1,m//2+1):
            for x in states[i]:
                for y in states[m-i]:
                    current.add(enc.product(x,y) & mask)
        states.append(current)

    @cache
    def prefixes(m, height):
        mask = (1 << (height*enc.stride)) - 1
        if height >= min(m,n-m+1):
            return states[m]
        return {p if p.bit_length() <= height*enc.stride else p & mask for p in states[m]}

    # A functional (l_0,...,l_H) returns sum l_h [t^h] E_word.
    contexts = [set() for _ in range(n+1)]
    contexts[n].add((1,))

    def record(size, L):
        L = list(L[:size])   # a word of size m has h at most m-1
        while L and not L[-1]:
            L.pop()
        if not L:
            return
        # A common power of z leaves all coefficient inequalities unchanged.
        shift = min(((p & -p).bit_length()-1)//enc.w for p in L if p)*enc.w
        if shift:
            L = [p >> shift for p in L]
        contexts[size].add(tuple(L))

    def check_packed(p):
        # A little-endian digit can be read without unpacking the whole vector.
        mask = (1 << enc.w)-1
        a = p & mask
        p >>= enc.w
        b = p & mask
        p >>= enc.w
        while p:
            c = p & mask
            if b*b < a*c:
                return False
            a,b = b,c
            p >>= enc.w
        return True

    for m in range(n,cutoff,-1):
        for L in contexts[m]:
            H = len(L)-1
            R = list(L) + [0]
            for h, q in enumerate(L):
                if h:
                    R[h-1] += q
                R[h+1] += q << enc.w
            record(m-1,R)
            if H == 0:
                continue  # every skew product has at least two trees
            for small in range(1,m//2+1):
                heavy = m-small
                for B in prefixes(small,min(H,small)):
                    # product contributes t E_small E_heavy
                    V = [0] * H
                    j = 0
                    while B:
                        q = B & enc.low
                        B >>= enc.stride
                        if q:
                            for h in range(H-j):
                                V[h] += q * L[h+j+1]
                        j += 1
                    record(heavy,V)
    checks = 0
    prefixes.cache_clear()
    for m in range(1,cutoff+1):
        if native and contexts[m] and not estimate:
            from collections import defaultdict
            from context_native import evaluate
            groups = defaultdict(list)
            for L in contexts[m]:
                groups[len(L)].append(L)
            for height, forms in groups.items():
                checks += evaluate(forms,prefixes(m,height),enc,height)
                prefixes.cache_clear()
            continue
        for L in contexts[m]:
            H = len(L)-1
            # Only prefixes used by this linear form can influence the output.
            A = prefixes(m,H+1)
            if estimate:
                checks += len(A)
                continue
            # Dot product by a single coefficient of the Cauchy product.
            mirror = 0
            for q in L:
                mirror = (mirror << enc.stride) + q
            shift = H * enc.stride
            for p in A:
                v = ((p * mirror) >> shift) & enc.low
                if not check_packed(v):
                    raise ValueError(dict(n=n,size=m,linear_form=L,
                                          state=p,gamma=unpack(v,enc.w)))
            checks += len(A)
    return dict(n=n,cutoff=cutoff,estimate=estimate,native=native,terminal_evaluations=checks,
                context_counts=[len(group) for group in contexts[1:]],
                rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('cutoff',type=int)
    parser.add_argument('--estimate',action='store_true')
    parser.add_argument('--native',action='store_true')
    args = parser.parse_args()
    if not (args.n//2<=args.cutoff<args.n):
        parser.error('cutoff must cover every smaller child and be less than n')
    start = time.monotonic()
    result = search(args.n,args.cutoff,args.estimate,args.native)
    result['seconds'] = round(time.monotonic()-start,2)
    print(json.dumps(result))
