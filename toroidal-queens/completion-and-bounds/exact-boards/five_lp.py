"""Rational Delsarte certificate for the five-coordinate board."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
def run():
    def key(p):
        a=sum(x in (1,4) for x in p);b=sum(x in (2,3) for x in p)
        return tuple(sorted((a,b)))
    groups={}
    for q in product(range(5),repeat=5):groups.setdefault(key(q),[]).append(q)
    names=sorted(groups);cols=[k for k in names if k[0]>0]
    def char(w,group):
        k=sum(sum(x*y for x,y in zip(w,q))%5==0 for q in group)
        return Fraction(5*k-len(group),4)
    A=np.array([[int(char(groups[k][0],groups[c])) for c in cols] for k in names])
    weights=np.array([len(groups[c]) for c in cols])
    result=linprog(-weights,A_ub=-A,b_ub=np.ones(len(A)),bounds=(0,None))
    y=[Fraction(-float(t)).limit_denominator() for t in result.ineqlin.marginals]
    assert all(t>=0 for t in y) and all(sum(t*a for t,a in zip(y,col))<=-w for col,w in zip(A.T,weights))
    print("dual bound",1+sum(y),flush=True)
    Path('logs/five_lp.json').write_text(json.dumps([[k,str(t)] for k,t in zip(names,y) if t])+'\n')
if __name__=='__main__':run()
