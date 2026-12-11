"""Allow each occupied mod-5 cell an independently chosen order-five parallel orbit."""
from itertools import product,combinations
from pathlib import Path
import subprocess,json,random
def run():
    seed=set(map(tuple,json.loads(Path('witnesses/packing_25_0_1_2.json').read_text())))
    orbit={};ids={};low={};linegroups={}
    D=[v for v in product((-1,0,1),repeat=3) if next((x for x in v if x),0)==1]
    for x,y,z in product(range(25),range(5),range(25)):
        i=len(orbit)+1
        q=(x,y,z); orbit[i]=[(x,y+t,(z+2*t)%25) for t in range(0,25,5)]
        low.setdefault(tuple(x%5 for x in q),[]).append(i)
        ids[q]=i
        for j,v in enumerate(D):
            k=next(i for i,a in enumerate(v) if a)
            a,b=[(u-c*q[k])%25 for l,(u,c) in enumerate(zip(q,v)) if l!=k]
            s=(0,5,10)
            da,db=[u-c*s[k] for l,(u,c) in enumerate(zip(s,v)) if l!=k]
            a,b=min(((a+t*da)%25,(b+t*db)%25) for t in range(5))
            linegroups.setdefault((j,a,b),[]).append(i)
    base=set(tuple(sorted((-a,-b))) for g in linegroups.values() for a,b in combinations(g,2))
    active={tuple(x%5 for x in q) for q in seed}
    holes=sorted(set(low)-active);rng=random.Random(80)
    for trial in range(60):
        target=active|{holes[trial%len(holes)]}
        if trial>=len(holes):
            r=1+trial%3
            target-=set(rng.sample(sorted(active),r))
            target|=set(rng.sample(sorted(set(low)-target),r))
        allowed={i for c in target for i in low[c]}
        cs=[low[c] for c in sorted(target)]
        cs.extend((u,v) for u,v in base if -u in allowed and -v in allowed)
        # Translate by a multiple of five to fix one occupied cell's high digits.
        c=min(target);cs.append([low[c][0]])
        cnf=f'p cnf {len(orbit)} {len(cs)}\n'+''.join(' '.join(map(str,k))+' 0\n' for k in cs)
        res=subprocess.run(['kissat','-q','--time=3'],input=cnf,text=True,capture_output=True)
        print(trial,res.returncode,flush=True)
        if res.returncode==10:
            used={int(v) for line in res.stdout.splitlines() if line.startswith('v ') for v in line.split()[1:] if int(v)>0}&allowed
            found=[q for i in used for q in orbit[i]]
            Path('witnesses/residue25.json').write_text(json.dumps(found)+'\n')
            return
if __name__=='__main__':run()
