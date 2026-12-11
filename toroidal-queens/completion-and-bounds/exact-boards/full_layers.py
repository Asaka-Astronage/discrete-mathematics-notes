"""Classify full cubes by toroidal queen layers and compatibility at separation one."""
from itertools import product

def layers(n):
    mask = (1 << n) - 1
    def rot(bits,k):
        return ((bits << k) | (bits >> (n-k))) & mask
    def visit(rows,used,up,down):
        if len(rows)==n:
            yield tuple(rows)
            return
        choices=mask & ~(used|up|down)
        while choices:
            bit=choices & -choices
            choices ^= bit
            yield from visit(rows+[bit.bit_length()-1],used|bit,rot(up|bit,1),rot(down|bit,n-1))
    return list(visit([],0,0,0))

def classify(n):
    from functools import lru_cache
    patterns=layers(n)
    cells=[[0]*n for _ in range(n)]
    for i,p in enumerate(patterns):
        for y,z in enumerate(p):
            cells[y][z] |= 1<<i
    all_bits=(1<<len(patterns))-1
    @lru_cache(None)
    def successors(i,gap):
        forbidden=0
        for y,z in enumerate(patterns[i]):
            for dy,dz in product((-gap,0,gap),repeat=2):
                forbidden |= cells[(y+dy)%n][(z+dz)%n]
        return all_bits^forbidden
    solutions=[]
    def extend(prefix,domains):
        if not domains:
            solutions.append(prefix)
            return
        choices=domains[0]
        while choices:
            bit=choices & -choices
            i=bit.bit_length()-1
            choices^=bit
            tail=[]
            for gap,old in enumerate(domains[1:],1):
                new=old & successors(i,min(gap,n-gap))
                if not new:
                    break
                tail.append(new)
            else:
                extend(prefix+[i],tail)
    start=sum(1<<i for i,p in enumerate(patterns) if p[0]==0)
    extend([], [start]+[all_bits]*(n-1))
    nonlinear=0
    for ids in solutions:
        a,b=patterns[ids[1]][0],patterns[ids[0]][1]
        nonlinear+=any(z!=(a*x+b*y)%n for x,i in enumerate(ids) for y,z in enumerate(patterns[i]))
    print(n,"2d",len(patterns),"full through origin",len(solutions),"all full",n*len(solutions),"nonlinear",nonlinear,flush=True)

if __name__=="__main__":
    for n in (11,13):
        classify(n)
