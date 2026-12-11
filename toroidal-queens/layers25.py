"""Lift a partial simultaneous difference permutation to complete parallel layers."""
from functools import cache
from itertools import combinations

def best_layers():
    n=25
    best = []
    parameters = None
    for a in range(n):
        for c in range(n):
            f=[(a*x+c*(x//5))%n for x in range(n)]
            attack=[0]*n
            for x,y in combinations(range(n),2):
                if any((f[x]-f[y]-s*(x-y))%n==0 for s in range(-3,4)):
                    attack[x]|=1<<y
                    attack[y]|=1<<x
            @cache
            def maximum(mask):
                if not mask:
                    return 0
                bit=mask & -mask
                rest=mask^bit
                yes=bit|maximum(rest & ~attack[bit.bit_length()-1])
                no=maximum(rest)
                return yes if yes.bit_count()>no.bit_count() else no
            mask=maximum((1<<n)-1)
            if mask.bit_count()>len(best):
                parameters=(a,c)
                best=[x for x in range(n) if mask>>x&1]
            maximum.cache_clear()
    return parameters,best

if __name__=="__main__":
    print(best_layers())
