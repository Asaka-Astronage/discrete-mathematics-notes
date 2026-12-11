"""Rebuild every quotient graph by physical moves and test the residual decision by CaDiCaL."""
import itertools as it,json,subprocess,tempfile
from pathlib import Path
def graph(period):
    owner={};rep=[]
    for q in it.product(range(25),repeat=3):
        if q in owner:continue
        for s in range(5):
            owner[tuple((x+s*v)%25 for x,v in zip(q,period))]=len(rep)
        rep.append(q)
    steps=set()
    for t in range(1,25):
        for d in it.product((0,t,-t),repeat=3):
            if any(d):steps.add(tuple(i%25 for i in d))
    adj=[]
    for q in rep:
        adj.append({owner[((q[0]+x)%25,(q[1]+y)%25,(q[2]+z)%25)] for x,y,z in steps})
    return owner,adj
def check(cases):
    owner,adj=graph(cases[0]['period'])
    for case in cases:
        fixed={owner[tuple(q)] for q in case['fixed']}
        forbidden=set.union(*(adj[i] for i in fixed))
        assert not forbidden&fixed
        goal=(106 if any(case['period']) else 526)-len(fixed)
        avail=sorted(set(range(len(adj)))-fixed-forbidden)
        vs={v:i+1 for i,v in enumerate(avail)};cs=[]
        for v,i in vs.items():
            cs.extend([[-i,-vs[u]] for u in adj[v] if u in vs and u<v])
        # Count rejected vertices by a sequential upper bound.
        budget=len(avail)-goal;k=len(vs)
        if budget<0:cs.append([])
        else:
            previous=[]
            for i in vs.values():
                new=[]
                for j in range(min(len(previous)+1,budget+1)):
                    k+=1;new.append(k)
                    if j<len(previous):cs.append([-previous[j],k])
                    cs.append(([i] if j==0 else [i,-previous[j-1]])+[k])
                if len(new)>budget:cs.append([-new[-1]])
                previous=new
        with tempfile.NamedTemporaryFile(mode='w',suffix='.cnf') as f:
            f.write(f'p cnf {k} {len(cs)}\n');f.writelines(' '.join(map(str,c))+' 0\n' for c in cs);f.flush()
            r=subprocess.run(['cadical','-q',f.name],capture_output=True)
        print(case['name'],len(fixed),len(avail),goal,r.returncode,flush=True)
        if r.returncode != 20:
            raise RuntimeError(f"{case['name']}: expected UNSAT (20), got {r.returncode}")
if __name__=='__main__':
    scopes=json.loads(Path('logs/repair_scopes.json').read_text())
    for v in [(0,5,10),(5,5,10),(0,0,0)]:check([s for s in scopes if tuple(s['period'])==v])
