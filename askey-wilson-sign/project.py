"""Systematic q projections and optional injective packing of A,C,q.

Requires the local GMP executable built from projection.cpp. See SETUP.md.
"""
import argparse
import json
from math import factorial, prod
from pathlib import Path
import random
import subprocess

from slices import denominator


def degree(rows):
    return sum((r-rows[0]%2)//2-i for i,r in enumerate(rows))


def sum_at_one(rows, a, c):
    n = len(rows)
    p = rows[0]%2
    u = [r//2 for r in rows]
    num = prod(factorial(r) for r in rows)
    num *= prod(u[j]-u[i] for j in range(n) for i in range(j))
    den = prod(factorial(x)*factorial(p+2*i) for i,x in enumerate(u))
    d = degree(rows)
    value, rem = divmod(num*((1+a)*(1+c))**d,den*2**d)
    assert rem == 0
    return value


def check(rows_list,alpha,gamma,u,v,separate_a=False):
    N = max(max(x) for x in rows_list)
    rank = max(map(len,rows_list))
    d = max(map(degree,rows_list))
    esum = max(sum(denominator(x))-degree(x) for x in rows_list)
    maxsum = max(map(sum,rows_list))
    # Cauchy estimate, |q|=1, |A|=|C|=1/2, then sum the projection's fibers.
    bound = factorial(rank)*2**maxsum*(25*max(N,1)*u*v)**d*(d+1)**2
    bits = 64*((bound.bit_length()+1+63)//64)
    joint = alpha is None
    if joint:
        alpha, gamma = esum+1, (esum+1)*(d+1)
    elif separate_a:
        alpha = (esum+gamma*d+1) * (-1 if alpha<0 else 1)
    cmd = [str(Path(__file__).resolve().parent/'.build'/'projection'),
           *map(str,(max(N,1),rank,bits,alpha,gamma,u,v))]
    data = ''.join(f"{len(row)} "+' '.join(map(str,row))+'\n' for row in rows_list)
    proc = subprocess.run(cmd,input=data,text=True,capture_output=True,check=False)
    lines = proc.stdout.splitlines()
    for row,line in zip(rows_list,lines):
        code,number = line.split()
        if code!='OK':
            print(json.dumps(dict(rows=row, code=code,index=int(number),alpha=alpha,
                                  gamma=gamma,u=u,v=v,bits=bits)),flush=True)
            raise SystemExit(1)
        expected = sum_at_one(row,u,v)
        assert int(number)==expected%((1<<bits)-1), (row,number,expected)
    if proc.returncode or len(lines)!=len(rows_list):
        raise RuntimeError((proc.returncode,proc.stderr,len(lines),len(rows_list)))
    mode = "joint" if joint else ("A_and_q" if separate_a else "projection")
    print(json.dumps(dict(mode=mode,N=N,rank=rank,
                          max_degree=d,bits=bits,alpha=alpha,gamma=gamma,u=u,v=v,
                          blocks=len(rows_list),negative=0)),flush=True)


def make_cases(N,rank,trials,seed):
    rng = random.Random(seed)
    cases = set()
    for p in [0,1]:
        available = list(range(p,N+1,2))
        for m in range(1,min(len(available),rank)+1):
            for jump in [1,2,3]:
                cases.update(tuple(available[i:i+m*jump:jump])
                             for i in range(len(available)-(m-1)*jump))
            for _ in range(trials):
                cases.add(tuple(sorted(rng.sample(available,m))))
    return sorted(cases)


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--N",type=int,default=26)
    ap.add_argument("--rank",type=int,default=5)
    ap.add_argument("--trials",type=int,default=12)
    ap.add_argument("--seed",type=int,default=2729)
    ap.add_argument("--joint",action="store_true")
    ap.add_argument("--separate-a",action="store_true",help="retain each A degree at C=v*q**gamma")
    ap.add_argument("--window",type=int,default=4,help="joint cases per degree band")
    ap.add_argument("--degree",type=int,default=18)
    ap.add_argument("--params",type=int,nargs=4,action="append",metavar=("alpha","gamma","u","v"))
    args = ap.parse_args()
    rows = make_cases(args.N,args.rank,args.trials,args.seed)
    if args.joint:
        rng=random.Random(args.seed)
        for lo in range(0,args.degree+1,3):
            band=[r for r in rows if lo<=degree(r)<=min(lo+2,args.degree)]
            if band:
                check(rng.sample(band,min(len(band),args.window)),None,None,1,1)
    else:
        for alpha,gamma,u,v in args.params or [(0,0,1,1),(1,4,2,1),(3,0,1,3)]:
            if args.separate_a:
                for lo in range(0,args.degree+1,5):
                    band=[r for r in rows if lo<=degree(r)<=min(lo+4,args.degree)]
                    if band:
                        check(band,alpha,gamma,u,v,True)
            else:
                check(rows,alpha,gamma,u,v)
