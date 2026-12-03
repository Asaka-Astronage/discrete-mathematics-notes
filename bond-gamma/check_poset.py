"""Direct incidence-algebra check from Section 2, without recurrence (3.1)."""
from argparse import ArgumentParser
from math import comb
from pathlib import Path

def full_poset(n):
    start=tuple((1<<j,0) for j in range(n))
    elements=[start]; ids={start:0}; below=[0]
    for index,p in enumerate(elements):
        ancestors=below[index] | (1<<index)
        for j,(b,v) in enumerate(p):
            for i,(a,w) in enumerate(p[:j]):
                keep=p[:i]+p[i+1:j]+p[j+1:]
                for step in (0,1):
                    q=tuple(sorted(keep+((a|b,w+v+step),)))
                    if q not in ids:
                        ids[q]=len(elements);elements.append(q);below.append(0)
                    below[ids[q]] |= ancestors
    return elements,below

def connected_masks(n,g):
    adj=[0]*n; shift=0
    for b in range(n):
        for a in range(b):
            if (g>>shift)&1:adj[a]|=1<<b;adj[b]|=1<<a
            shift+=1
    ok=[False]*(1<<n)
    for s in range(1,1<<n):
        todo=seen=s&-s
        while todo:
            bit=todo&-todo;todo^=bit
            fresh=adj[bit.bit_length()-1]&s&~seen
            seen|=fresh;todo|=fresh
        ok[s]=(seen==s)
    return ok

def main(last):
    for n in range(1,last+1):
        elements,below=full_poset(n)
        # Several weightings can have the same unweighted partition.
        groups={}
        for i,p in enumerate(elements):
            blocks=tuple(b for b,_ in p)
            groups[blocks]=groups.get(blocks,0)|(1<<i)
        tops=[(i,p[0][1]) for i,p in enumerate(elements) if len(p)==1]
        assert len(tops)==n
        count=0
        for line in Path(f"baseline{n}.tsv").read_text().splitlines():
            g,*gamma=map(int,line.split())
            ok=connected_masks(n,g)
            active=0
            for blocks,states in groups.items():
                if all(ok[b] for b in blocks):active|=states
            values=[0]*len(elements);values[0]=1
            pending=active & ~1
            while pending:
                b=pending&-pending;pending^=b;i=b.bit_length()-1
                pred=below[i]&active;total=0
                while pred:
                    b=pred&-pred;pred^=b;total+=values[b.bit_length()-1]
                values[i]=-total
            for i,w in tops:
                expected=sum(a*comb(n-1-2*j,w-j) for j,a in enumerate(gamma)
                             if 0<=w-j<=n-1-2*j)
                assert (-1)**(n-1)*values[i]==expected,(n,g,w)
            count+=1
        print(f"n={n} connected={count} full_weighted_partitions={len(elements)} PASS",flush=True)

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('last',type=int,default=7,nargs='?',choices=range(1,8))
    main(p.parse_args().last)
