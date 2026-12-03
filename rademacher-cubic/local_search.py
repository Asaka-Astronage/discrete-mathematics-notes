"""Reproducible structured and local integer search. All comparisons are exact."""
import argparse
from collections import Counter
from random import Random
from search import bounds, C_HI, SCALE


def moment(weights):
    counts = [1]
    for x in weights:
        if x == 0:
            continue
        new = counts + [0]*x
        for j, v in enumerate(counts):
            new[j+x] += v
        counts = new
    s = sum(weights)
    return sum(v*abs(s-2*j)**3 for j,v in enumerate(counts))


def check(n, weights):
    d, w = sum(t*t for t in weights), sum(t**4 for t in weights)
    if not d or n*w == d*d:
        return None
    m = sum(t != 0 for t in weights)
    total = moment(weights)
    lo, hi, den = bounds(n,m,total,d,w)
    if lo <= C_HI*den:
        raise ArithmeticError((n,weights,lo,hi,den))
    return lo//den


def run(seed, restarts, steps, dimensions):
    rng = Random(seed)
    for n in dimensions:
        best = None
        tested = 0
        for run_id in range(restarts):
            base = rng.randint(3,17)
            if run_id % 5 == 0:
                weights = [rng.randint(0, 2*base) for _ in range(n)]
            elif run_id % 5 == 1:
                weights = [base]*n
                for j in range(rng.randint(1,n)):
                    weights[j] = 0
            elif run_id % 5 == 2:
                weights = [base+rng.choice([-1,0,1]) for _ in range(n)]
            elif run_id % 5 == 3:
                weights = [base]*(n-1) + [rng.randint(base+1, n*base)]
            else:
                pool = [0, 1, base, base+1, 2*base]
                weights = rng.choices(pool,k=n)
            score = check(n,weights)
            tested += score is not None
            if score is not None and (best is None or score<best[0]):
                best = score, sorted(Counter(weights).items())
            for _ in range(steps):
                new = weights.copy()
                for idx in rng.sample(range(n), k=rng.choice([1,1,1,2,3])):
                    new[idx] = max(0, new[idx]+rng.choice([-base,-3,-1,1,2,base]))
                trial = check(n,new)
                if trial is None:
                    continue
                tested += 1
                if best is None or trial<best[0]:
                    best = trial, sorted(Counter(new).items())
                if score is None or trial<=score:
                    weights, score = new, trial
        print(n, tested, (best[0]*10**9)//SCALE, best[1], flush=True)


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--seed',type=int,default=260817802)
    ap.add_argument('--restarts',type=int,default=50)
    ap.add_argument('--steps',type=int,default=100)
    ap.add_argument('dimensions',nargs='+',type=int)
    args=ap.parse_args()
    run(args.seed,args.restarts,args.steps,args.dimensions)
