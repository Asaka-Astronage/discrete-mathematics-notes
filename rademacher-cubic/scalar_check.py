"""Rigorous two-variable rational box certificate for the odd-dimensional proof."""
from fractions import Fraction as Q
from collections import Counter


def box(z0,z1,u0,u1):
    # Pointwise lower bound for W on this closed rectangle.
    num=(1+z0)**2*u0**2-u1**4/12+Q(12,13)*(1-z1**2)**2
    den=(1+max(0,u1**2-1+z1**2)/13)**2
    if num > Q(13,10)*den:
        return "outside",None
    central = 2*u1
    if z0>0:
        central = min(central,Q(48,125)*u1**2/z0)
    tails = Q(46,32)*u1**4*(1/(2-z1)**3 + 1/(2+z0)**3 + Q(7,54))
    lower=(3*(1-z1)+Q(3,2)*z0**2-Q(91,100)-Q(11,10)*min(1-z0,u1)
           +Q(9,20)*u0**2-central-tails)
    if lower>0:
        return "positive",lower
    return None,None


def certify():
    counts=Counter()
    frontier=[(Q(0),Q(1),Q(0),Q(5,4),0)]
    min_lower=None
    while frontier:
        z0,z1,u0,u1,depth=frontier.pop()
        tag,lower=box(z0,z1,u0,u1)
        counts["nodes"]+=1
        counts["depth"]=max(counts["depth"],depth)
        if tag:
            counts[tag]+=1
            if lower is not None and (min_lower is None or min_lower>lower):
                min_lower=lower
            continue
        if depth>=40:
            raise ArithmeticError(("unresolved box",z0,z1,u0,u1))
        if z1-z0>u1-u0:
            mid=(z0+z1)/2
            frontier.extend([(z0,mid,u0,u1,depth+1),(mid,z1,u0,u1,depth+1)])
        else:
            mid=(u0+u1)/2
            frontier.extend([(z0,z1,u0,mid,depth+1),(z0,z1,mid,u1,depth+1)])
    print(dict(counts))
    print("minimum positive leaf lower bound:",min_lower)
    if not counts["positive"] or not counts["outside"]:
        raise ArithmeticError("missing part of cover")


if __name__=="__main__":
    certify()
