"""Exact search on integral binary nestohedra via (28), using grouped coordinates."""
import argparse
from functools import cache
from math import comb, factorial
from fractions import Fraction
import json
import random
from matchings import check_lc, unpack
from search import scores


def grouped_kernel(a,y,k):
    if y==0:
        return int(k==0)
    if a==0 or 2*k>y:
        return 0
    # a/(a+y) times the multinomial (a+y)!/((a+k)!k!(y-2k)!).
    return (a*comb(a+y,y-k)*comb(y-k,k))//(a+y)


def polynomial(parents, copies, atoms, max_degree=None, unary_band=None):
    """parents are in preorder/topological order with root parent -1."""
    e=sum(copies)
    r=sum(atoms)
    width=(comb(r+e-1,e)*3**e).bit_length()
    children=[[] for _ in atoms]
    for v in range(1,len(parents)):
        children[parents[v]].append(v)
    cap=e//2 if max_degree is None else min(max_degree,e//2)
    if unary_band is not None:
        cap=min(unary_band,e)
    mask=(1<<((cap+1)*width))-1

    @cache
    def kernel(a,y):
        if unary_band is not None:
            return sum(grouped_kernel(a,y,(y-u)//2)<<(width*u)
                       for u in range(y%2,min(y,cap)+1,2))
        return sum(grouped_kernel(a,y,k)<<(width*k) for k in range(min(y//2,cap)+1))

    def visit(v,extra):
        bound=extra+copies[v]
        row=[kernel(atoms[v],y) for y in range(bound+1)]
        for child in children[v]:
            part=visit(child,bound)
            row=[sum(row[h]*part[y-h] for h in range(y+1)) & mask
                 for y in range(bound+1)]
        return row[copies[v]:]

    packed=visit(0,0)[0]
    return unpack(packed,width)


def candidate(rng,nodes,e,shape):
    if shape=='chain':
        parents=[-1]+list(range(nodes-1))
    elif shape=='star':
        parents=[-1]+[0]*(nodes-1)
    elif shape=='comb':
        parents=[-1]+[max(0,2*((v-1)//2)) for v in range(1,nodes)]
    else:
        parents=[-1]+[rng.randrange(v) for v in range(1,nodes)]
    copies=[1]*nodes
    favored = rng.randrange(nodes)
    for _ in range(e-nodes):
        v=favored if rng.randrange(4)==0 else rng.randrange(nodes)
        copies[v]+=1
    atoms = [rng.choice((1,1,1,2,3,5,17,128,4096,1000000)) for _ in range(nodes)]
    for p in set(parents[1:]):
        if rng.randrange(5)==0:
            atoms[p]=0
    return parents,copies,atoms


def mutate(params,rng):
    p,w,a=map(list,params)
    mode=rng.randrange(3)
    i=rng.randrange(len(w))
    if mode==0:
        a[i]=rng.choice((1,2,3,8,23,100,8192,1000000))
    elif mode==1:
        j=rng.randrange(len(w))
        if w[i]>1:
            jump=rng.randint(1,w[i]-1)
            w[i]-=jump;w[j]+=jump
    elif i:
        p[i]=rng.randrange(i)
    # Ensure that every leaf denotes a nonempty support.
    for v in range(len(w)):
        if v not in p[1:] and a[v]==0:
            a[v]=1
    return p,w,a


def main(trials,seed,max_e,first):
    rng=random.Random(seed)
    shapes=('star','chain','comb','random')
    best={}
    stats={}
    largest=0
    for i in range(trials):
        shape=rng.choice(shapes)
        key=rng.choice(('first','raw','newton')) if not first else 'first'
        if i%4 and key in best:
            params=mutate(best[key][1],rng)
            shape='mutated'
        else:
            e=rng.randint(11,max_e)
            nodes=rng.randint(2,min(e,14))
            params=candidate(rng,nodes,e,shape)
        p,w,a=params
        e=sum(w); r=sum(a)
        n=e+2*r-1
        vals=polynomial(p,w,a,2 if first else None)
        try:
            check_lc(vals)
        except ValueError:
            print(json.dumps(dict(n=n,parents=p,weights=w,atoms=a,gamma_shifted=vals)),flush=True)
            raise
        largest=max(n,largest)
        stats[shape]=stats.get(shape,0)+1
        if len(vals)<3:
            continue
        if first:
            report=[('first',Fraction(vals[1]**2,vals[0]*vals[2]),1)]
        else:
            ans=scores(vals)
            report=[(key,*x) for key,x in zip(('raw','newton','first'),ans)]
        for objective,ratio,j in report:
            if objective not in best or ratio<best[objective][0]:
                best[objective]=(ratio,params,j)
    print(json.dumps(dict(seed=seed,trials=trials,max_e=max_e,first_only=first,
                          largest_n=largest,counts=stats)),flush=True)
    for key,(ratio,(p,w,a),j) in best.items():
        print(json.dumps(dict(objective=key,ratio=str(ratio),index_after_shift=j,
                              parents=p,weights=w,atoms=a)),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--trials',type=int,default=500)
    parser.add_argument('--seed',type=int,default=20261129)
    parser.add_argument('--max-e',type=int,default=32)
    parser.add_argument('--first',action='store_true')
    args=parser.parse_args()
    main(args.trials,args.seed,args.max_e,args.first)
