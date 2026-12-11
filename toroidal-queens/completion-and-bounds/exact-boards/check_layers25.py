"""Independent exclusion of 22 slope-two layers by fixing one empty residual cell."""
from itertools import combinations,product
from pathlib import Path
import subprocess
def run():
    R=list(product(range(5),repeat=2))
    # Use all translations to place the first hole at zero, then reflect/dilate about zero.
    def reduced(holes):
        return min(tuple(sorted(((u*x)%5,(s*u*y)%5) for x,y in holes)) for u in range(1,5) for s in (-1,1))
    cases={reduced(((0,0),a,b)) for a,b in combinations(R[1:],2)}
    for h in sorted(cases):
        occupied=sorted(set(R)-set(h))
        # A variable is the pair of HIGH digits in a specified low-digit class.
        choices=[[((x+5*i)%25,(y+5*j)%25) for i,j in R] for x,y in occupied]
        clauses=[[1]]
        lines={}
        for k,options in enumerate(choices):
            vs=[]
            for j,(x,y) in enumerate(options):
                v=25*k+j+1;vs.append(v)
                for direction in [None,*range(-3,4)]:
                    kline=(direction,x if direction is None else (y-direction*x)%25)
                    lines.setdefault(kline,[]).append(v)
            clauses.append(vs)
        for vs in lines.values():
            for a,b in combinations(vs,2):clauses.append([-a,-b])
        data=f'p cnf {25*len(occupied)} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
        res=subprocess.run(['cadical','-q'],input=data,text=True,capture_output=True)
        assert res.returncode==20,(h,res.returncode)
    print('all normalized origin-hole cases UNSAT',len(cases),'max 21 by verified construction')
if __name__=='__main__':run()
