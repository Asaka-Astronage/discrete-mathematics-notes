"""Independent full-layer catalogue and compatibility test using row differences."""
import itertools
import numpy as np
p=17
def layers():
    path=[0]*p
    def rec(i,c,d,e):
        if i==p:
            yield tuple(path);return
        for z in range(p):
            a,b,f=1<<z,1<<((z-i)%p),1<<((z+i)%p)
            if c&a or d&b or e&f:continue
            path[i]=z
            yield from rec(i+1,c|a,d|b,e|f)
    yield from rec(1,1,1,1)
def canonical_orbit(L):
    for i in range(p):
        for u in range(1,p):
            for s in (-1,1):
                seq=tuple(s*u*(L[(j*pow(u,-1,p)+i)%p]-L[i])%p for j in range(p))
                yield seq;yield tuple(seq.index(j) for j in range(p))
def mates(q,g,table):
    # Filter candidate permutations by the cross-layer Chebyshev tests.
    ids=np.arange(len(table))
    for j in range(p):
        bad={(q[(j+i*g)%p]+k*g)%p for i,k in itertools.product((-1,0,1),repeat=2)}
        mask=np.array([x not in bad for x in range(p)])
        ids=ids[mask[table[ids,j]]]
        if len(ids)==0:break
    return ids
def fits(q,r,g):
    return all((r[(y+i*g)%p]-q[y])%p not in (0,g,p-g) for y in range(p) for i in (-1,0,1))
def extend(remaining,tab):
    if not remaining:return 1
    (g,ids),*rest=remaining
    total=0
    for i in ids:
        nxt=[]
        for h,js in rest:
            valid=[j for j in js if fits(tab[i],tab[j],(h-g)%p)]
            if not valid:break
            nxt.append((h,valid))
        else:total+=extend(nxt,tab)
    return total
def six_with_anchor(dom,table):
    # List compatible pairs as edges, then seek any five-clique.
    entries=[(x,i) for x,ids in dom for i in ids]
    adj=[set() for _ in entries]
    for k,(x,i) in enumerate(entries):
        for j in range(k):
            y,h=entries[j]
            if x!=y and fits(table[h],table[i],(x-y)%p):adj[j].add(k)
    def grow(cand,need):
        if need==0:return 1
        return sum(grow(cand&adj[i],need-1) for i in cand if len(cand&adj[i])>=need-1)
    return grow(set(range(len(entries))),5)
def intercepts(a):
    slopes=sorted({(u-a*v)%p for u,v in itertools.product((-1,0,1),repeat=2)})
    # At x=0 normalize f(0)=0. Store the used labels independently for every slope.
    vals=[0];masks=[1]*len(slopes);counts=[0,0]
    def rec(x,used):
        if x==p:
            counts[any(z!=x*vals[1]%p for x,z in enumerate(vals))]+=1;return
        for b in range(p):
            bits=[1<<((b-s*x)%p) for s in slopes]
            if any(v&m for v,m in zip(bits,used)):continue
            vals.append(b);rec(x+1,[v|m for v,m in zip(bits,used)]);vals.pop()
    rec(1,masks);return counts
def main():
    norm=list(layers());tab=np.asarray(norm,dtype=np.int16)
    tab=np.concatenate([(tab+i)%p for i in range(p)])
    seen=set();total=0;classes=0;six=0
    for q in norm:
        if all(z==i*q[1]%p for i,z in enumerate(q)) or q in seen:continue
        classes+=1;seen.update(canonical_orbit(q))
        dom=[(g,mates(q,g,tab)) for g in range(1,p)]
        six+=six_with_anchor(dom,tab)
        if all(len(ids) for _,ids in dom):total+=extend(sorted(dom,key=lambda x:len(x[1])),tab)
    counts=[intercepts(a) for a in range(2,16)]
    print("normalized",len(norm),"nonlinear covered",len(seen),"classes",classes,"six with nonlinear anchor",six,"extensions of nonlinear representatives",total)
    print("per slope 2..15 affine/nonlinear intercept functions normalized",counts)
    print("full cubes",p*sum(sum(c) for c in counts))
if __name__=='__main__':main()
