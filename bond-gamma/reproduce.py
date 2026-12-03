"""Literal connected-block recurrence (3.1), over the integers."""
import argparse
from functools import cache
from math import comb
from pathlib import Path

def bit(a, b):
    a, b = sorted((a, b))
    return 1 << (b * (b - 1) // 2 + a)

@cache
def partitions(n):
    if n == 0:
        return [()]
    vertex = 1 << (n - 1)
    answer = []
    for blocks in partitions(n - 1):
        answer.append(blocks + (vertex,))
        for i in range(len(blocks)):
            answer.append(blocks[:i] + (blocks[i] | vertex,) + blocks[i+1:])
    return answer

def times(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

def induced(n, graph, mask):
    vertices = [i for i in range(n) if mask >> i & 1]
    code = sum(bit(i,j) for j,b in enumerate(vertices)
               for i,a in enumerate(vertices[:j]) if graph & bit(a,b))
    return len(vertices), code

@cache
def connected(n, g):
    seen = {0}
    while True:
        expanded = seen | {b for a in seen for b in range(n)
                           if a != b and g & bit(a,b)}
        if expanded == seen:
            return len(seen) == n
        seen = expanded

@cache
def mobius(n, graph):
    if not connected(n, graph):
        raise ValueError("expected connected graph")
    if n == 1:
        return (1,)
    blocks = {}
    for mask in range(1, (1 << n) - 1):
        h = induced(n, graph, mask)
        if connected(*h):
            blocks[mask] = mobius(*h)
    total = [0] * n
    for partition in partitions(n):
        if len(partition) == 1 or not all(b in blocks for b in partition):
            continue
        term = (1,)
        for b in partition:
            term = times(term, blocks[b])
        term = times(term, (1,) * len(partition))
        for i, a in enumerate(term):
            total[i] -= a
    return tuple(total)

def gamma(p):
    d = len(p)-1
    residual = list(p)
    result = []
    for j in range(d//2 + 1):
        a = residual[j]
        result.append(a)
        for k in range(d-2*j+1):
            residual[j+k] -= a * comb(d-2*j,k)
    assert not any(residual), (p, residual)
    return tuple(result)

def main(last):
    for n in range(1,last+1):
        sign = (-1)**(n-1)
        complete = (1 << (n*(n-1)//2)) - 1
        check = (1,)
        for i in range(1,n):
            check = times(check,(n-i,i))
        assert tuple(sign*x for x in mobius(n,complete)) == check
        path = sum(bit(i,i+1) for i in range(n-1))
        assert tuple(sign*x for x in mobius(n,path)) == tuple(
            comb(n,j)*comb(n,j+1)//n for j in range(n))
        count = 0
        with Path(f"baseline{n}.tsv").open("w") as out:
            for line in Path(f"connected{n}.txt").read_text().splitlines():
                g = int(line)
                v = gamma([sign*x for x in mobius(n,g)])
                assert min(v) >= 0, (n,g,v)
                print(g,*v,sep="\t",file=out)
                count += 1
        print(f"n={n} connected={count} (1) PASS", flush=True)

if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("last",type=int,choices=range(1,9),default=7,nargs="?")
    main(parser.parse_args().last)
