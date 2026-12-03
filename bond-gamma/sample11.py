"""Deterministic pair generator, scoring and local search on 11 vertices."""
import argparse
import itertools
import json
import random
import subprocess
from pathlib import Path

N=11
V=range(N)
EDGES=list(itertools.combinations(V,2))
def bit(a,b):
    a,b=sorted((a,b))
    return 1 << (b*(b-1)//2+a)
BITS=[bit(a,b) for a,b in EDGES]
def graph(es):
    return sum(bit(a,b) for a,b in set(tuple(sorted(p)) for p in es))
def connected(g):
    seen=1
    while True:
        old=seen
        for (a,b),e in zip(EDGES,BITS):
            if g&e and seen&((1<<a)|(1<<b)):
                seen|=(1<<a)|(1<<b)
        if seen==old: return seen==(1<<N)-1
def deletions(g):
    return [(g,g^e) for e in BITS if g&e and connected(g^e)]

def chord_sets():
    cycle=graph((i,(i+1)%N) for i in V)
    chords=[(a,b) for (a,b),e in zip(EDGES,BITS) if not e&cycle]
    actions=[{(a,b):bit((s*a+r)%N,(s*b+r)%N) for a,b in chords}
             for r in V for s in (1,-1)]
    for k in range(4):
        for add in itertools.combinations(chords,k):
            mask=graph(add)
            if any(sum(action[e] for e in add)<mask for action in actions): continue
            yield cycle|mask

def random_graph(rng,round_id):
    density=rng.choice([.03,.08,.19,.32,.5,.7,.85,.96])
    tree=graph((i,rng.randrange(i)) for i in range(1,N))
    g=tree
    if round_id%4==0: # trees with a small number of extra edges
        free=[e for e in BITS if not tree&e]
        for e in rng.sample(free,rng.randrange(1,7)): g|=e
    elif round_id%4==1: # random bipartite graphs + one edge
        split=rng.randrange(2,N-1)
        g=graph((i,j) for i in range(split) for j in range(split,N) if rng.random()<density)
        for i in range(split): g |= bit(i,split)
        for j in range(split,N): g |= bit(0,j)
        if rng.randrange(2): g |= bit(0,1)
    elif round_id%4==2: # two dense pieces with a thin join
        split=rng.randrange(3,N-2)
        g=graph((a,b) for a,b in EDGES if (a<split)==(b<split) and rng.random()<.83)
        for i in range(1,N): g |= bit(i-1,i)
        g |= bit(rng.randrange(split),rng.randrange(split,N))
    else:
        for e in BITS:
            if rng.random()<density: g|=e
    return g

def main(rounds,seed):
    rng=random.Random(seed)
    memory={}
    stats={}
    def vector_batch(pairs):
        unseen=sorted({g for pair in pairs for g in pair}-memory.keys())
        if unseen:
            proc=subprocess.run([str(Path(__file__).resolve().parent / ".build" / "search"),"stdin",str(N)],input="".join(f"{g}\n" for g in unseen),
                                text=True,capture_output=True)
            if proc.returncode: raise RuntimeError(proc.stderr)
            for line in proc.stdout.splitlines():
                g,*v=map(int,line.split())
                assert len(v)==(N+1)//2 and min(v)>=0
                memory[g]=v
            assert all(g in memory for g in unseen)
    def check(label,pairs):
        pairs=sorted(set(pairs));vector_batch(pairs)
        record=stats.setdefault(label,dict(batches=0,pair_visits=0,minima=None))
        record['batches']+=1;record['pair_visits']+=len(pairs)
        scores=[]
        for g,h in pairs:
            delta=[a-b for a,b in zip(memory[g],memory[h])]
            if min(delta)<0:
                raise RuntimeError((N,g,h,delta))
            if record['minima'] is None: record['minima']=delta[:]
            record['minima']=list(map(min,record['minima'],delta))
            # Exact lexicographic ranking, prioritizing small top coefficient.
            scores.append((tuple(reversed(delta)),g,h))
        return sorted(scores)
    cycles=list(chord_sets())
    check('cycle_0_to_3_chords',[pair for g in cycles for pair in deletions(g)])
    print('cycle_representatives',len(cycles),'checked',stats,flush=True)
    parents=[]
    for batch in range(rounds):
        graphs={random_graph(rng,i) for i in range(150)}
        seeds=check('random_all_deletions',[pair for g in graphs for pair in deletions(g)])
        parents=(parents+[(g,h) for _,g,h in seeds[:8]])[-24:]
        nearby=[]
        for g,h in parents:
            for e in rng.sample(BITS,12):
                if e==g^h:continue
                if connected(h^e):nearby.append((g^e,h^e))
        results=check('local_common_edge_flip',nearby)
        parents=[(g,h) for _,g,h in results[:8]]+rng.sample(parents,min(8,len(parents)))
        print('batch',batch+1,'graphs_evaluated',len(memory),flush=True)
    print(json.dumps(dict(order=N,rounds=rounds,seed=seed,cycle_representatives=len(cycles),
                          total_distinct_graphs=len(memory),searches=stats),sort_keys=True))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rounds',type=int,default=16)
    p.add_argument('--seed',type=int,default=412);a=p.parse_args();main(a.rounds,a.seed)
