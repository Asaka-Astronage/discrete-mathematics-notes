"""Independent SAT test for a compatible family with no common candidate point."""
from itertools import product,combinations
from pathlib import Path
import sys,json,subprocess
def run(n,h):
    pts=list(product(range(n),repeat=3));ds=[v for v in product((-1,0,1),repeat=3) if next((a for a in v if a),0)==1]
    groups=[];lines={};idx=1
    for v in ds:
        group={}
        for p in pts:
            if p in group:continue
            line=[tuple((x+t*s)%n for x,s in zip(p,v)) for t in range(n)]
            lines[idx]=line
            for q in line:group[q]=idx
            idx+=1
        groups.append(group)
    clauses=[[-g[p] for g in groups] for p in pts]
    def hist(variables):
        nonlocal idx
        # Threshold bits c_j mean >= j of the inputs, encoded by truth table for small n.
        bits=[]
        for j in range(1,len(variables)+1):
            t=idx;idx+=1;bits.append(t)
            for sub in combinations(variables,j):clauses.append([t,*(-s for s in sub)])
            for sub in combinations(variables,len(variables)-j+1):clauses.append([-t,*sub])
        return bits
    lits=sorted(set(groups[0].values()))
    # Exactly h for the first family. The plane constraints propagate the mass.
    # Use a dynamic unary counter to avoid long combination expansions.
    old=[]
    for a in lits:
        cur=[]
        for j in range(min(len(old)+1,h+1)):
            t=idx;idx+=1;cur.append(t)
            if j<len(old):clauses.extend([[-old[j],t],[-t,old[j],a]])
            else: clauses.append([-t,a])
            if j:clauses.extend([[-t,old[j-1]],[-old[j-1],-a,t]])
            else:clauses.append([-a,t])
        old=cur
    clauses.extend([[old[h-1]],[-old[h]]])
    normals={tuple(a*pow(next(x for x in w if x),-1,n)%n for a in w) for w in pts if any(w)}
    for w in normals:
        I=[i for i,v in enumerate(ds) if sum(a*b for a,b in zip(v,w))%n==0]
        if len(I)<2:continue
        for b in range(n):
            plane=[p for p in pts if sum(a*x for a,x in zip(w,p))%n==b]
            hs=[hist(sorted({groups[i][p] for p in plane})) for i in I]
            for row in hs[1:]:
                for a,c in zip(hs[0],row):clauses.extend([[-a,c],[a,-c]])
    base=[' '.join(map(str,c))+' 0' for c in clauses]
    # WLOG fix the first projected plane set up to translations and common dilations,
    # using the pivot-independent plane coordinates extracted at first coordinate zero.
    v=ds[0];pivot=v.index(1);others=[j for j in range(3) if j!=pivot]
    coords={tuple(p[j] for j in others):i for p,i in groups[0].items() if p[pivot]==0}
    unseen=set(combinations(sorted(coords),h));roots=[]
    while unseen:
        s=next(iter(unseen));roots.append(s)
        for a,b in coords:
            for u in range(1,n):
                unseen.discard(tuple(sorted(((u*x+a)%n,(u*y+b)%n) for x,y in s)))
    print(n,h,'roots',len(roots),flush=True)
    for s in roots:
        fixed=[str(coords[q])+' 0' for q in s]
        cnf=f'p cnf {idx-1} {len(base)+len(fixed)}\n'+'\n'.join(base+fixed)+'\n'
        res=subprocess.run(['kissat','-q'],input=cnf,text=True,capture_output=True)
        if res.returncode==10:
            sol={int(t) for l in res.stdout.splitlines() if l.startswith('v ') for t in l.split()[1:] if int(t)>0}
            family=[sorted(min(lines[j]) for j in set(g.values())&sol) for g in groups]
            Path(f'witnesses/phantom_{n}_{h}.json').write_text(json.dumps(list(zip(ds,family)))+'\n')
            print('SAT no candidate',flush=True);return
        assert res.returncode==20,res.stderr
    print('UNSAT no candidate',flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
