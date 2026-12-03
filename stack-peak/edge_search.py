"""Exact search focused on the first inequality above the number of descents."""
import argparse
from fractions import Fraction
import json
import random
from matchings import gamma, packing_width, stack_sort
from search import make_candidate, mutate


def first_three(word):
    # Store coefficient of each x^j, j=0,1,2, as a height polynomial in base 2**w.
    # In a state with k binary nodes and h+1 components, j=k+h-des(word).
    # All exponents are nonnegative by the grammar recurrence.
    w = packing_width(len(word))
    low = (1 << w)-1

    def calc(lo, hi):
        if hi-lo == 1:
            return (1,0,0)
        end = word.index(max(word[lo:hi]),lo,hi)+1
        if end == hi:
            a,b,c = calc(lo,hi-1)
            return (a+(a>>w), b+(b>>w)+(a<<w), c+(c>>w)+(b<<w))
        a,b,c = calc(lo,end)
        p,q,r = calc(end,hi)
        return ((a*p)<<w,(a*q+b*p)<<w,(a*r+b*q+c*p)<<w)

    return tuple(x & low for x in calc(0,len(word)))


def pointed(n, rng):
    # Many disjoint short blocks with a common increasing tail. Repeated
    # grouping introduces several places where surplus components may merge.
    parts = []
    used = 0
    while used<n*2//3:
        size = min(rng.choice((1,1,2,2,2,3,4,6,12,20)),n*2//3-used)
        parts.append(tuple(range(1,size+1)))
        used += size
    while len(parts)>1:
        take=rng.randint(2,min(8,len(parts)))
        where=rng.randrange(len(parts)-take+1)
        group=parts[where:where+take]
        room = n-used
        tail=min(rng.choice((0,0,1,take//2,take-1,take+2)),room)
        size=sum(map(len,group))
        shift=size
        value=[]
        for p in group:
            shift-=len(p)
            value.extend(v+shift for v in p)
        value.extend(range(size+1,size+tail+1))
        used+=tail
        parts[where:where+take]=[tuple(value)]
    return parts[0]+tuple(range(used+1,n+1))


def main(n, trials, seed):
    rng=random.Random(seed)
    best=None
    current=None
    current_score=None
    stats={}
    for i in range(trials):
        phase=i%10
        if current is not None and phase<5:
            pi=mutate(current,rng)
            kind='mutation'
        elif phase in (5,6):
            pi=pointed(n,rng)
            kind='hierarchical-blocks'
        else:
            kind=rng.choice(('image','blocks','layered'))
            pi=make_candidate(n,kind,rng)
        a,b,c=first_three(pi)
        counts=stats.setdefault(kind,[0,0,0])
        counts[0]+=1
        counts[1]+=bool(a)
        if b*b<a*c:
            print(json.dumps(dict(pi=pi,first_three=(a,b,c))),flush=True)
            raise ValueError('failed first coefficient inequality')
        if a*c:
            counts[2]+=1
            score=Fraction(b*b,a*c)
            if best is None or score<best[0]:
                best=(score,pi,(a,b,c))
            if current_score is None or score<=current_score or rng.randrange(15)==0:
                current_score,current=score,pi
        if i%71==70 and best:
            current_score,current=best[:2]
    score,pi,triple=best
    print(json.dumps(dict(n=n,seed=seed,trials=trials,stats=stats,
                          minimum=str(score),pi=pi,first_three=triple,
                          descents=sum(a>b for a,b in zip(pi,pi[1:])))),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('n',type=int)
    cli.add_argument('--trials',type=int,default=1000)
    cli.add_argument('--seed',type=int,default=20261129)
    opt=cli.parse_args()
    main(opt.n,opt.trials,opt.seed)
