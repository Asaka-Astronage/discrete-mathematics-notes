"""Separate upper check: anchor only the forced seven-point classes, solve residual with SAT."""
from itertools import combinations,permutations,product
from functools import lru_cache
import subprocess,sys
def verify(target):
    P=list(product(range(5),repeat=3)); ID={p:i for i,p in enumerate(P)}
    par=list(product(range(2),repeat=3))
    def crt(p,t):return tuple(a+5*((b-a)%2) for a,b in zip(p,t))
    D={tuple(k*x%10 for x in v) for v in product((-1,0,1),repeat=3) for k in range(1,10)}
    # Build the raw displacement neighborhoods across parity classes directly modulo ten.
    blocked={}
    for g in range(8):
        for i,p in enumerate(P):
            a=crt(p,par[0])
            blocked[g,i]=sum(1<<j for j,q in enumerate(P) if tuple((u-v)%10 for u,v in zip(crt(q,par[g]),a)) in D)
    def build(selected,remaining):
        if len(selected)==7:
            yield tuple(selected);return
        while remaining.bit_count()>=7-len(selected):
            b=remaining&-remaining;remaining^=b;i=b.bit_length()-1
            yield from build(selected+[i],remaining&~blocked[0,i])
    U=(1<<125)-1
    # Re-anchor each optimum at a vertex, independently generate just the origin cases.
    origin=list(build([0],U&~blocked[0,0]&~1))
    def translate(p,t):return tuple(sorted(ID[tuple((a+b)%5 for a,b in zip(P[i],t))] for i in p))
    opts=sorted({translate(p,t) for p in origin for t in P})
    roots=set(origin);reps=[]
    while roots:
        a=next(iter(roots));reps.append(a)
        for perm in permutations(range(3)):
            for u in (1,2):
                for v in product((-1,1),repeat=3):
                    q=[ID[tuple((u*s*P[i][j])%5 for s,j in zip(v,perm))] for i in a]
                    for i in q:roots.discard(translate(q,tuple(-x for x in P[i])))
    print('rooted size-seven sets',len(origin),'all',len(opts),'orbit reps',len(reps),flush=True)
    pool=(1<<len(opts))-1
    raw=[bytearray((len(opts)+7)//8) for i in P]
    for j,pat in enumerate(opts):
        for i in pat:raw[i][j//8]|=1<<(j%8)
    incidence=list(map(lambda x:int.from_bytes(x,'little'),raw))
    deny={}
    for key,mask in blocked.items():
        value=0
        while mask:
            b=mask&-mask;mask^=b;value|=incidence[b.bit_length()-1]
        deny[key]=value
    @lru_cache(maxsize=20000)
    def bans(g,pat):
        a=b=0
        for i in pat:a|=blocked[g,i];b|=deny[g,i]
        return a,b
    def residual(dom,need):
        if sum(min(7,B.bit_count()) for B in dom.values())<need:return False
        # Use a clique cover within each leftover group for a quick rigorous upper bound.
        def cover(B):
            m=0
            while B:
                cand=B;m+=1
                while cand:
                    i=(cand&-cand).bit_length()-1;B^=1<<i;cand&=B&blocked[0,i]
            return min(7,m)
        if sum(cover(B) for B in dom.values())<need:return False
        cells=[(g,i) for g,B in dom.items() for i in range(125) if B>>i&1]
        cls=[[-a-1,-b-1] for a,(g,i) in enumerate(cells) for b,(h,j) in enumerate(cells[:a]) if blocked[g^h,i]>>j&1]
        var=len(cells);prev=[]
        for x in range(1,len(cells)+1):
            out=[]
            for k in range(min(x,need)):
                var+=1;z=var;out.append(z)
                cls.append([-z,x]+([prev[k]] if k<len(prev) else []))
                if k:cls.append([-z,prev[k-1]])
            prev=out
        cls.append([prev[-1]])
        cnf=f'p cnf {var} {len(cls)}\n'+''.join(' '.join(map(str,l))+' 0\n' for l in cls)
        res=subprocess.run(['kissat','-q'],input=cnf,text=True,capture_output=True)
        assert res.returncode in (10,20)
        return res.returncode==10
    dense=target-8*6 # at least this many classes of size 7
    def visit(dom,rest):
        if not dom:return residual(rest,target-7*dense)
        b=min(dom,key=lambda j:dom[j].bit_count())
        bits=dom[b]
        while bits:
            bit=bits&-bits;bits^=bit;pat=opts[bit.bit_length()-1]
            dd={j:(B&~bans(b^j,pat)[1]) for j,B in dom.items() if j!=b}
            if not all(dd.values()):continue
            rr={j:(B&~bans(b^j,pat)[0]) for j,B in rest.items()}
            if sum(min(7,B.bit_count()) for B in rr.values())<target-7*dense:continue
            if visit(dd,rr):return True
        return False
    for no,p in enumerate(reps):
        for dense_others in combinations(range(1,8),dense-1):
            dom={g:pool&~bans(g,p)[1] for g in dense_others}
            rest={g:U&~bans(g,p)[0] for g in range(1,8) if g not in dom}
            assert not visit(dom,rest),(target,p,dense_others)
        print('checked root',no+1,flush=True)
    print('independent UNSAT',target,flush=True)
if __name__=='__main__':verify(int(sys.argv[1]))
