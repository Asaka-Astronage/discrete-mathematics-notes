"""List k-row skeletons with at most one puncture per row, with a simultaneous deletion check."""
from itertools import product
from functools import lru_cache
from full_layers import layers

def run(n,k):
    P=layers(n); idx={p:i for i,p in enumerate(P)};m=len(P)
    at=[[0]*n for _ in range(n)]
    for i,p in enumerate(P):
        for y,z in enumerate(p):at[y][z]|=1<<i
    full=(1<<m)-1
    adj=[0]*m
    for i,p in enumerate(P):
        if p[0]:continue
        bad={((y+a)%n,(p[y]+b)%n) for y in range(1,n) for a,b in product((-1,0,1),repeat=2)}
        clean=one=full
        for y,z in bad:
            u=at[y][z];one=(one&~u)|clean;clean &= ~u
        js=[]
        while one:
            b=one&-one;one^=b;js.append(b.bit_length()-1)
        for dy,dz in product(range(n),repeat=2):
            def trans(j):return idx[tuple((P[j][(y-dy)%n]+dz)%n for y in range(n))]
            a=trans(i)
            for j in js:adj[a]|=1<<trans(j)
    # Map pair tables at gap one to all other gaps by common dilation.
    rel=[None]*n;rel[1]=adj
    for gap in range(2,n):
        inv=pow(gap,-1,n)
        mp=[idx[tuple(gap*p[y*inv%n]%n for y in range(n))] for p in P]
        new=[0]*m
        for i,bits in enumerate(adj):
            s=0
            while bits:
                b=bits&-bits;bits^=b;s|=1<<mp[b.bit_length()-1]
            new[mp[i]]=s
        rel[gap]=new
    @lru_cache(maxsize=200000)
    def collisions(i,j,g):
        out=[]
        for y,z in enumerate(P[i]):
            for y2 in (y,(y+g)%n,(y-g)%n):
                if (P[j][y2]-z)%n in (0,g,n-g):out.append((y,y2))
        return out
    def possible(edges):
        erased={}
        def cover():
            for x,y,u,v in edges:
                if erased.get(x)==u or erased.get(y)==v:continue
                for row,vertex in ((x,u),(y,v)):
                    if row not in erased:
                        erased[row]=vertex
                        if cover():return True
                        del erased[row]
                return False
            return True
        return cover()
    counts=[0,0];example=None
    def search(chosen,dom,edges):
        nonlocal example
        if len(chosen)==k:
            c=P[chosen[0][1]][0];b=(P[chosen[0][1]][1]-c)%n
            t,i=chosen[1];a=(P[i][0]-c)*pow(t,-1,n)%n
            fits=all((z-c-b*y-a*x)%n==0 for x,j in chosen for y,z in enumerate(P[j]))
            fits= fits and all((a*vx+b*vy-vz)%n for vx,vy,vz in product((-1,0,1),repeat=3) if (vx,vy,vz)!=(0,0,0))
            counts[not fits]+=1
            if not fits and example is None:example=chosen[:]
            return
        while len(dom)>=k-len(chosen):
            (x,opts),*dom=dom
            while opts:
                bit=opts&-opts;opts^=bit;i=bit.bit_length()-1
                rest=[(y,s) for y,r in dom if (s:=r&rel[y-x][i])]
                if len(rest)+len(chosen)+1>=k:
                    more=edges+[(z,x,u,v) for z,j in chosen for u,v in collisions(j,i,x-z)]
                    if not more or possible(more):search(chosen+[(x,i)],rest,more)
    for i,p in enumerate(P):
        if not p[0]:
            search([(0,i)],[(x,rel[x][i]) for x in range(1,n)],[])
    expected = {(11,6): 6048, (13,8): 38016}
    if (n,k) in expected and counts != [expected[n,k], 0]:
        raise ValueError(f'unexpected counts {counts}')
    print(n,k,'contained in full affine plane / other',counts,'exception',example,flush=True)
if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))
