"""Finite exceptional sets for fixed powers by a polynomial certificate modulo 65537."""
import argparse
import json
from math import factorial
from random import Random

P = 65537


def trim(x):
    while x and not x[-1]:
        x.pop()
    return x


def add(x, y, scale=1):
    z = x[:] + [0]*max(0, len(y)-len(x))
    for i, v in enumerate(y):
        z[i] = (z[i]+scale*v) % P
    return trim(z)


def mul(x, y):
    if not x or not y:
        return []
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                z[i+j] += a*b
    return trim([v%P for v in z])


def poly_power(x, e):
    result = [1]
    while e:
        if e%2:
            result = mul(result,x)
        e //= 2
        if e:
            x = mul(x,x)
    return result


def divide(x, y):
    x = x[:]
    inverse = pow(y[-1],-1,P)
    quot = [0]*max(0,len(x)-len(y)+1)
    while x and len(x)>=len(y):
        h = len(x)-len(y)
        c = x[-1]*inverse % P
        quot[h] = c
        for i in range(len(y)):
            x[h+i] = (x[h+i]-c*y[i]) % P
        trim(x)
    return trim(quot), x


def gcd_polys(x,y):
    while y:
        x,y = y,divide(x,y)[1]
    return x


def normal_relation(power, depth):
    # B_i(x) and B_i(x-1) are binomial polynomials.
    d = power-1
    a = b = [1]
    coeffs = []
    for i in range(1,depth+1):
        a = mul(a,[1-i,1])
        b = mul(b,[-i,1])
        diff = add(poly_power(a,power),poly_power(b,power),-1)
        scale = pow(factorial(i),-power,P)
        coeffs.append([(v*scale)%P for v in diff])
    work = [[0]*d+[1]] + [[] for _ in range(depth-1)]
    for j in range(depth):
        quotient,work[j] = divide(work[j],coeffs[0])
        for h in range(1,depth-j):
            work[j+h] = add(work[j+h],mul(quotient,coeffs[h]),-1)
    return [v+[0]*(d-len(v)) for v in work]


def certificate(power, depth):
    d=power-1
    relation = normal_relation(power,depth)
    # A monomial x^i T^j grows like T^(2i/l+j) on the range s=O_l(a^2).
    max_i = (depth*power-1)//2
    current = [[0]*d for _ in range(depth)]
    current[0][0] = 1
    columns,monomials = [],[]
    for i in range(max_i+1):
        for j in range(depth):
            if 2*i+power*j < depth*power:
                col = [0]*(j*d) + [v for row in current[:depth-j] for v in row]
                columns.append(col)
                monomials.append((i,j))
        changed = [[0]+row[:-1] for row in current]
        for j,row in enumerate(current):
            if row[-1]:
                for h in range(depth-j):
                    changed[h+j]=[(v+row[-1]*z)%P for v,z in zip(changed[h+j],relation[h])]
        current = changed
    # Row echelon + back substitution. Each free coordinate gives a rationally
    # liftable null vector if all rows have pivots modulo P.
    matrix = [list(row) for row in zip(*columns)]
    nrow,ncol=len(matrix),len(columns)
    pivots=[]
    for c in range(ncol):
        h=len(pivots)
        if h==nrow:
            break
        k=next((k for k in range(h,nrow) if matrix[k][c]),None)
        if k is None:
            continue
        matrix[h],matrix[k]=matrix[k],matrix[h]
        inv=pow(matrix[h][c],-1,P)
        matrix[h]=[(x*inv)%P for x in matrix[h]]
        pivot=matrix[h]
        for k in range(h+1,nrow):
            scale=matrix[k][c]
            if scale:
                matrix[k][c:]=[(a-scale*b)%P for a,b in zip(matrix[k][c:],pivot[c:])]
        pivots.append(c)
    if len(pivots)!=nrow:
        return None
    polys=[]
    for c in sorted(set(range(ncol))-set(pivots)):
        vec=[0]*ncol
        vec[c]=1
        for h in reversed(range(nrow)):
            j=pivots[h]
            vec[j]=-sum(x*y for x,y in zip(matrix[h][j+1:],vec[j+1:]))%P
        if any(sum(columns[j][i]*v for j,v in enumerate(vec))%P for i in range(nrow)):
            raise ArithmeticError("kernel relation")
        at_one=[0]*(max_i+1)
        for (i,j),v in zip(monomials,vec):
            at_one[i]=(at_one[i]+v)%P
        polys.append(trim(at_one))
    f=next((v for v in polys if len(v)==max_i+1),None)
    if f is None:
        return None
    rng=Random(power*100+depth)
    for trial in range(16):
        g=[]
        for v in polys:
            g=add(g,v,rng.randrange(P))
        if len(g)==max_i+1 and len(gcd_polys(f,g))==1:
            return dict(l=power,depth=depth,rank=nrow,columns=ncol,degree=max_i,trial=trial)
    return None


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--l-min",type=int,default=5)
    cli.add_argument("--l-max",type=int,default=15)
    args=cli.parse_args()
    for power in range(args.l_min,args.l_max+1):
        for depth in range(3,12):
            witness=certificate(power,depth)
            if witness:
                print(json.dumps(witness),flush=True)
                break
        else:
            raise ArithmeticError(f"no certificate for exponent {power}")
