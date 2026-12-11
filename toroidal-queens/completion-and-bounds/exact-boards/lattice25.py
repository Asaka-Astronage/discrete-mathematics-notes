"""Screen nonperiodic, truncated affine lattices using their toroidal conflict graph."""
from pathlib import Path
from itertools import product
import numpy as np, subprocess,json
def run():
    n=25
    pts=np.array(list(product(range(n),repeat=3)),dtype=np.int16)
    dirs=np.array(sorted({tuple(t*a%n for a in v) for v in product((-1,0,1),repeat=3) for t in range(1,n) if any(v)}),dtype=np.int16)
    # Count conflict edges in all intercept classes at once, allowing each wrap vector.
    hist=np.zeros((49,49,49),dtype=int)
    for v in dirs:
        for delta in product(*[(a-25,a) if a else (0,) for a in v]):
            hist[tuple(x+24 for x in delta)]=np.prod([25-abs(x) for x in delta])
    dr=np.argwhere(hist)-24;weights=hist[tuple((dr+24).T)]
    trials=[]
    for m in (19,20,21,22,23,24,26,27,28,29):
        for a in range(1,m//2+1):
            for b in range(a,m//2+1):
                coll=(a*dr[:,0]+b*dr[:,1]-dr[:,2])%m==0
                trials.append((weights[coll].sum()/m,m,a,b))
    for approx,m,a,b in sorted(trials)[:50]:
        label=(a*pts[:,0]+b*pts[:,1]-pts[:,2])%m
        best=0
        for c in sorted(set([0,m//2,int(np.argmax(np.bincount(label)))])):
            ids=np.flatnonzero(label==c);q=pts[ids]
            if len(q)<=525:continue
            rev=np.full(n**3,-1);rev[ids]=np.arange(len(ids))
            delta=(q[:,None,:]+dirs)%n
            code=(delta[:,:,0]*n+delta[:,:,1])*n+delta[:,:,2]
            neighbors=rev[code]; rows=[]
            for row in neighbors:
                val=row[row>=0];rows.append(' '.join(map(str,[len(val),*val])))
            proc=subprocess.run(['./walk','50000','413'],input=str(len(q))+'\n'+'\n'.join(rows),text=True,capture_output=True,check=True)
            selected=q[list(map(int,proc.stdout.split()))]
            best=max(best,len(selected))
            if len(selected)>525:
                Path('witnesses/lattice25.json').write_text(json.dumps(selected.tolist())+'\n')
                print('FOUND',len(selected),flush=True);return
        print(m,a,b,'best',best,flush=True)
if __name__=='__main__':run()
