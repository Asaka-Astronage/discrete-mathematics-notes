"""Test inequalities near the highest possible gamma degrees using unary counts."""
import argparse
from fractions import Fraction
import json
import random
from laminar_search import candidate, mutate, polynomial


def run(trials,e_max,band,seed):
    rng=random.Random(seed)
    best={};covered=positive=largest=0
    for i in range(trials):
        key=rng.choice(('newton','top'))
        if i%3 and key in best:
            params=mutate(best[key][1],rng)
        else:
            e=rng.randint(11,e_max)
            params=candidate(rng,rng.randint(2,min(18,e)),e,
                             rng.choice(('chain','star','comb','random')))
        p,w,a=params
        e=sum(w)
        n=e+2*sum(a)-1
        largest=max(largest,n)
        vals=polynomial(p,w,a,unary_band=band)
        if i<4:
            all_vals=polynomial(p,w,a)
            expected=[0]*(min(e,band)+1)
            for j,c in enumerate(all_vals):
                u=e-2*j
                if u<len(expected):
                    expected[u]=c
            assert list(vals)+[0]*(len(expected)-len(vals))==expected
        if not vals:
            continue
        low=next(u for u,c in enumerate(vals) if c)
        D=(e-low)//2
        first=True
        for u in range(low+2,len(vals)-2,2):
            l,c,h=vals[u+2],vals[u],vals[u-2]
            covered+=1
            if c*c<l*h:
                print(json.dumps(dict(n=n,parents=p,weights=w,atoms=a,unary=vals)),flush=True)
                raise ValueError('upper coefficient failure')
            if not l*h:
                continue
            ratio=Fraction(c*c,l*h)
            j=(e-u)//2
            scaled=ratio*Fraction(j*(D-j),(j+1)*(D-j+1))
            if 'newton' not in best or scaled<best['newton'][0]:
                best['newton']=scaled,params,j
            if first:
                positive+=1
                if 'top' not in best or ratio<best['top'][0]:
                    best['top']=ratio,params,j
                first=False
    print(json.dumps(dict(seed=seed,trials=trials,e_max=e_max,unary_band=band,
                          largest_n=largest,comparable_trials=positive,
                          tested_triples=covered)),flush=True)
    for key,(val,(p,w,a),j) in best.items():
        print(json.dumps(dict(objective=key,ratio=str(val),parents=p,weights=w,
                              atoms=a,index_after_shift=j)),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--trials',type=int,default=2000)
    parser.add_argument('--max-e',type=int,default=64)
    parser.add_argument('--band',type=int,default=12)
    parser.add_argument('--seed',type=int,default=99261129)
    args=parser.parse_args()
    run(args.trials,args.max_e,args.band,args.seed)
