"""Test whether completing two independently punctured dense parallel layers introduces an attack."""
from full_layers import layers
from itertools import product
def check(n):
    P=layers(n)
    rows=[[0]*n for _ in range(n)]
    for i,p in enumerate(P):
        for y,z in enumerate(p):rows[y][z]|=1<<i
    allbits=(1<<len(P))-1
    extra=good=0
    for p in P:
        if p[0]!=0:continue
        # Normalize first puncture to (0,0), layer gap to one.
        bad={( (y+a)%n,(p[y]+b)%n) for y in range(1,n) for a,b in product((-1,0,1),repeat=2)}
        clean=one=allbits
        for y,z in bad:
            m=rows[y][z]
            one=(one&~m)|clean
            clean &= ~m
        full=clean
        for a,b in product((-1,0,1),repeat=2):full &= ~rows[a%n][b%n]
        extra+=(one & ~full).bit_count()
        good+=full.bit_count()
    print(n,'compatible complete partners',good,'additional after punctures',extra)
if __name__=='__main__':
    for n in (11,13):check(n)
