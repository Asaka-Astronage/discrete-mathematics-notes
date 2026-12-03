"""Compare the deletion/contraction identities in PROOF.md with literal (3.1).

All calculations here use ordinary powers of t, regardless of gamma-positivity.
"""
from functools import cache
from pathlib import Path
import argparse
from reproduce import bit, connected, gamma, induced, mobius, partitions, times

def plus(p,q):
    n=max(len(p),len(q))
    return tuple(a+b for a,b in zip(p+(0,)*(n-len(p)),q+(0,)*(n-len(q))))
def minus(p):
    return tuple(-a for a in p)
def clean(p):
    p=tuple(p)
    while p and p[-1]==0: p=p[:-1]
    return p

@cache
def moment(n,g):
    # The auxiliary polynomial A_G(1), including disconnected graphs.
    tubes={}
    for b in range(1,1<<n):
        h=induced(n,g,b)
        if connected(*h): tubes[b]=mobius(*h)
    total=()
    for pi in partitions(n):
        if all(b in tubes for b in pi):
            term=(1,)
            for b in pi: term=times(term,tubes[b])
            total=plus(total,term)
    return clean(total)

@cache
def components(n,g):
    left=set(range(n)); result=[]
    while left:
        verts={min(left)}
        while True:
            nxt=verts|{b for a in verts for b in left if a!=b and g & bit(a,b)}
            if nxt==verts: break
            verts=nxt
        left-=verts
        result.append(sum(1<<i for i in verts))
    return tuple(result)

def contract(n,g,s):
    outside=[a for a in range(n) if not s & (1<<a)]
    fibers=[s]+[1<<a for a in outside]
    q=0
    for i,S in enumerate(fibers):
        for j,T in enumerate(fibers[:i]):
            if any(g & bit(a,b) for a in range(n) if S & (1<<a)
                   for b in range(n) if T & (1<<b)):
                q |= bit(i,j)
    return len(fibers),q

def check(n,g,a,b,stats):
    e=bit(a,b); h=g^e
    start=mobius(n,h) if connected(n,h) else ()
    predicted_f=start;predicted_A=moment(n,h)
    endpoints=1<<a|1<<b
    for s in range(1<<n):
        if s&endpoints!=endpoints:continue
        if not connected(*induced(n,g,s)):continue
        sn,hs=induced(n,h,s)
        comp=components(sn,hs)
        if len(comp)==1:continue
        assert len(comp)==2
        if sn==2:
            raw_weight=(-1,-1); typ='edge'
        elif min(x.bit_count() for x in comp)==1:
            c=max(comp,key=int.bit_count)
            raw_weight=minus(moment(*induced(sn,hs,c)));typ='singleton'
        else:
            typ='two_large'
            stats[typ]=stats.get(typ,0)+1
            continue
        stats[typ]=stats.get(typ,0)+1
        q=contract(n,g,s)
        predicted_f=plus(predicted_f,times(raw_weight,mobius(*q)))
        predicted_A=plus(predicted_A,times(raw_weight,moment(*q)))
    assert clean(predicted_f)==mobius(n,g), (n,g,e,predicted_f)
    assert clean(predicted_A)==moment(n,g), (n,g,e,predicted_A)
def main(last):
    for n in range(1,last+1):
        pairs=0;stats={}
        for line in Path(f"connected{n}.txt").read_text().splitlines():
            g=int(line)
            if n>1:
                aux=moment(n,g)+(0,)*(n+1-len(moment(n,g)))
                assert min(gamma(tuple((-1)**(n-1)*v for v in aux)))>=0
            for b in range(1,n):
                for a in range(b):
                    if g & bit(a,b):
                        check(n,g,a,b,stats);pairs+=1
        print(n,'all edge deletions',pairs,'tube occurrences',stats,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('last',type=int,default=7,nargs='?')
    main(p.parse_args().last)
