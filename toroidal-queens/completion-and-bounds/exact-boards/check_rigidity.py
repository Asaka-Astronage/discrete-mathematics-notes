"""Independent obstruction search with actual punctured layers and distinguished first two rows."""
from itertools import product
from functools import lru_cache
import sys
def check(n,k):
    def generate(p,cols,up,down):
        y=len(p)
        if y==n:yield p;return
        for z in range(n):
            u=(y+z)%n;d=(y-z)%n
            if z not in cols and u not in up and d not in down:
                yield from generate(p+(z,),cols|{z},up|{u},down|{d})
    rows=list(generate((),set(),set(),set()));ids={p:i for i,p in enumerate(rows)}
    fullm=[sum(1<<(n*y+z) for y,z in enumerate(p)) for p in rows]
    def neighbors(src):
        p=rows[src]
        banned=sum(1<<a for a in {n*((y+dy)%n)+(p[y]+dz)%n for y in range(1,n) for dy,dz in product((-1,0,1),repeat=2)})
        found=[]
        for i,m in enumerate(fullm):
            b=(m&banned)
            if b==0:found.extend((i,t) for t in range(n))
            elif b.bit_count()==1:found.append((i,(b.bit_length()-1)//n))
        return found
    adj={i:neighbors(i) for i,p in enumerate(rows) if p[0]==0}
    @lru_cache(maxsize=100000)
    def peers(i,t,gap):
        p=rows[i];z0=p[t];inv=pow(gap,-1,n)
        code=tuple((p[(t+gap*y)%n]-z0)*inv%n for y in range(n))
        out=set()
        for j,s in adj[ids[code]]:
            key=tuple((z0+gap*rows[j][(y-t)*inv%n])%n for y in range(n))
            out.add((ids[key],(t+gap*s)%n))
        return out
    slopes=[(p[1]-p[0])%n if all((p[0]+y*(p[1]-p[0])-z)%n==0 for y,z in enumerate(p)) else None for p in rows]
    def compatible_plane(i,j):
        b=slopes[i]
        if b is None or b!=slopes[j]:return None
        a=(rows[j][0]-rows[i][0])%n
        if any((a*da+b*db-dc)%n==0 for da,db,dc in product((-1,0,1),repeat=3) if any((da,db,dc))):return None
        return a,b
    def fill(dom,r):
        if r==0:return True
        if len(dom)<r:return False
        x=min(dom,key=lambda x:len(dom[x]))
        opts=dom[x];rest={y:s for y,s in dom.items() if y!=x}
        for i,t in opts:
            tail={y:s for y,v in rest.items() if (s:=v&peers(i,t,(y-x)%n))}
            if fill(tail,r-1):return True
        return fill(rest,r)
    for i,second in adj.items():
        for j,t in second: # gap is normalized to one
            plane=compatible_plane(i,j)
            dom={x:s for x in range(2,n) if (s:=peers(i,0,x)&peers(j,t,x-1))}
            if len(dom)<k-2:continue
            if plane is None:
                assert not fill(dom,k-2),(i,j)
            else:
                a,b=plane
                for x,opts in dom.items():
                    for u,s in opts:
                        if slopes[u]==b and rows[u][0]==a*x%n:continue
                        tail={y:w for y,v in dom.items() if x!=y and (w:=v&peers(u,s,(y-x)%n))}
                        assert not fill(tail,k-3),(i,j,x,u)
    # Reproduce full-board counts using rigidity, then independent brute line tests.
    planes=[]
    for a,b in product(range(n),repeat=2):
        p=[(x,y,(a*x+b*y)%n) for x,y in product(range(n),repeat=2)]
        if all(len({min((u-v)%n,(v-u)%n) for u,v in zip(q,(0,0,0))}-{0})>=2 for q in p[1:]):
            planes.append((a,b))
    print(n,'2D rows',len(rows),'rigid for',k,'dense slices; full through origin',len(planes),'all full',n*len(planes),flush=True)
if __name__=='__main__':check(*map(int,sys.argv[1:]))
