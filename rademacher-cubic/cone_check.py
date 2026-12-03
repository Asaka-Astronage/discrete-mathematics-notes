"""Rational homogeneous-polynomial certificate on cones of sorted amplitudes."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, lcm
from search import flat_total


def multiply(a,b):
    out=Counter()
    for i,x in a.items():
        if x:
            for j,y in b.items():
                out[i+j] += x*y
    return out


def add(a,b,fac=1):
    out=a.copy()
    for k,v in b.items():
        out[k] += fac*v
    return out


@cache
def tuples(m,d):
    out=[]
    for ix in combinations_with_replacement(range(m),d):
        ways=1
        for j,k in enumerate(ix):
            ways=ways*(j+1)//ix[:j+1].count(k)
        out.append((ix,sum(1<<(3*i) for i in ix),ways))
    return out


def power(s,d):
    ans={}
    for ix,key,ways in tuples(len(s),d):
        v=ways
        for i in ix:
            v*=s[i]
        ans[key]=v
    return ans


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def primitive(a):
    g=gcd(*a)
    return tuple(x//g for x in a)


class Problem:
    def __init__(self,n,ray_counts):
        self.n=n
        self.init=tuple((1,)*k+(0,)*(n-k) for k in ray_counts)
        # Choose an integer b with b/(256*sqrt(n)) > 7/40 > C.
        self.b=int(isqrt(n*(256*7)**2)//40 + 1)
        self.signs=list(product((-1,1),repeat=n-1))
        self.count=0
        self.maxdepth=0
        self.failed=None

    @cache
    def projections(self,v):
        return tuple(v[0]+dot(v[1:],s) for s in self.signs)

    def certify(self,vs):
        n=self.n
        m=len(vs)
        # Normalize ray representatives by their first coordinate to choose
        # a branch at the barycenter. Positive denominators are cleared.
        common = lcm(*(v[0] for v in vs))
        weights = [common//v[0] for v in vs]
        flat=next((i for i,v in enumerate(vs) if v[0]==v[-1]),None)
        hscale=128
        if flat is not None:
            h=[hscale*sum(v) for v in vs]
        else:
            h=[isqrt(hscale*hscale*n*dot(v,v)) for v in vs]
        if not min(h)>0:
            raise ArithmeticError("zero tangent denominator")
        linear = power(h,1)
        h2 = power(h,2)
        d=Counter()
        w=Counter()
        for column in zip(*vs):
            d=add(d,power(column,2))
            w=add(w,power(column,4))
        d2=multiply(d,d)
        # U=(sqrt(n)*M_n + b/(256*n))*D^2 - b/256*W.
        # Store 256*n*2^n times U.
        unit=256*n*(1<<n)
        u=Counter({k:x*(256*flat_total(n) + (self.b<<n)) for k,x in d2.items()})
        u=add(u,w,-n*(self.b<<n))
        hp=Counter()
        cubics=tuples(m,3)
        for ss in zip(*(self.projections(v) for v in vs)):
            if flat is not None and ss[flat]!=0:
                orient=1 if ss[flat]>0 else -1
            else:
                orient=1 if dot(ss,weights)>=0 else -1
            a=[orient*x for x in ss]
            b=[max(0,-x) for x in a]
            for (i,j,k),key,mult in cubics:
                hp[key]+=mult*(a[i]*a[j]*a[k]+2*b[i]*b[j]*b[k])
        # 2*(h/hscale)*U -(nD+(h/hscale)^2)*hp/2^(n-1).
        positive=multiply(linear,u)
        factor=add(h2,d,hscale*hscale*n)
        negative=multiply(factor,hp)
        return all(2*hscale*(1<<(n-1))*positive[k]>=unit*negative[k]
                   for k in positive.keys() | negative.keys())

    def visit(self,vs,depth,budget):
        self.count+=1
        self.maxdepth=max(depth,self.maxdepth)
        if self.count>budget:
            self.failed=vs
            return False
        if self.certify(vs):
            return True
        # Bisect the longest edge in the section a_1=1.
        _,i,j=max((Fraction(sum((x*v[0]-y*u[0])**2 for x,y in zip(u,v)),
                            (u[0]*v[0])**2),i,j)
                  for i,u in enumerate(vs) for j,v in enumerate(vs[:i]))
        mid=primitive(tuple(x*vs[j][0]+y*vs[i][0] for x,y in zip(vs[i],vs[j])))
        for idx in (i,j):
            child=list(vs)
            child[idx]=mid
            if not self.visit(tuple(child),depth+1,budget):
                return False
        return True


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("n",type=int)
    ap.add_argument("rays",nargs="*",type=int)
    ap.add_argument("--budget",type=int,default=1000000)
    args=ap.parse_args()
    prob=Problem(args.n,args.rays or range(1,args.n+1))
    ok=prob.visit(prob.init,0,args.budget)
    print("n",args.n,"rays",args.rays or "all","nodes",prob.count,"depth",prob.maxdepth,"certified",ok,flush=True)
    if not ok:
        print("pending cone",prob.failed,flush=True)
        raise SystemExit(1)


if __name__=="__main__":
    main()
