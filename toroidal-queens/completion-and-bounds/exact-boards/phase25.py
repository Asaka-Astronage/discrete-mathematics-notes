"""Vary high-digit height independently in five phases of each of 22 candidate layers."""
from itertools import product,combinations
from pathlib import Path
import json,subprocess,random,sys
def run(trials):
    rng=random.Random(381)
    P=json.loads(Path('witnesses/packing_25_0_1_2.json').read_text())
    seed=[(x,z%5) for x,y,z in P if y==0]
    new=[(x,b) for x,b in product(range(25),range(5)) if x not in dict(seed) and all((u%5,c)!=(x%5,b) for u,c in seed)]
    ds=[v for v in product((-1,0,1),repeat=3) if next((s for s in v if s),0)==1]
    cache={}
    def keys(q):
        if q in cache:return cache[q]
        x,y,z=q;out=[]
        for k,v in enumerate(ds):
            p=v.index(1)
            def label(t):
                w=(x,(y+t)%25,(z+2*t)%25)
                return tuple((a-b*w[p])%25 for j,(a,b) in enumerate(zip(w,v)) if j!=p)
            out.append((k,min(label(t) for t in (0,5,10,15,20))))
        cache[q]=out
        return out
    for it in range(trials):
        layers=seed+[new[it%len(new)]]
        if it>=len(new):
            for _ in range(1+it%4):
                i=rng.randrange(22);x,b=layers[i]
                j=rng.choice([j for j,(a,c) in enumerate(layers) if j!=i and a%5==x%5])
                a,c=layers[j];layers[i]=(a,b);layers[j]=(x,c)
        ids=[];lines={};cls=[];empties=[]
        for x,b in layers:
            for y in range(5):
                opt=[]
                for k in range(5):
                    q=(x,y,(2*y+b+5*k)%25)
                    ids.append(q);v=len(ids);opt.append(v)
                    for d in keys(q):lines.setdefault(d,[]).append(v)
                empties.append(550+len(empties)+1);cls.append(opt+[empties[-1]])
        for vs in lines.values():
            for a,b in combinations(vs,2):cls.append([-a,-b])
        # Sequential lower-threshold gates on the absent groups, forcing at most four.
        idx=660;prev=[]
        for x in empties:
            row=[]
            for j in range(min(5,len(prev)+1)):
                idx+=1;row.append(idx)
                if j<len(prev):cls.append([-prev[j],idx])
                if j:cls.append([-x,-prev[j-1],idx])
                else:cls.append([-x,idx])
            prev=row
        cls.append([-prev[4]])
        data=f'p cnf {idx} {len(cls)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cls)
        run=subprocess.run(['kissat','-q','--time=2'],input=data,text=True,capture_output=True)
        print(it,run.returncode,flush=True)
        if run.returncode==10:
            used={int(t)-1 for l in run.stdout.splitlines() if l.startswith('v ') for t in l[2:].split() if 1<=int(t)<=550}
            found=[(x,(y+t)%25,(z+2*t)%25) for i in used for x,y,z in [ids[i]] for t in range(0,25,5)]
            Path('witnesses/phase25.json').write_text(json.dumps(found)+'\n');return
if __name__=='__main__':run(int(sys.argv[1]))
