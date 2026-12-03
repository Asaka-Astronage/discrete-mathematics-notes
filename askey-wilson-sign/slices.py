"""Exact low-(A,C)-degree slices of normalized flag minors at integer q.

At a fixed q, the signless series for [x^k]p_r is computed directly from
(3.1) in Z[A,C]/(A^(L+1),C^(L+1)). No rational reconstruction is used.
"""
import argparse
import json
import random
from functools import lru_cache


def denominator(rows):
    p = rows[0]%2 if rows else 0
    return [r+s-1 for j,r in enumerate(rows) for s in range(p,r,2)
            if s not in rows[:j]]


class Truncation:
    def __init__(self, L):
        self.L = L
        self.indices = [(i,j) for i in range(L+1) for j in range(L+1)]
        self.products = [[(u*(L+1)+v,(i-u)*(L+1)+j-v)
                          for u in range(i+1) for v in range(j+1)]
                         for i,j in self.indices]
        self.zero = (0,)*len(self.indices)
        self.one = (1,)+self.zero[1:]

    def mul(self,x,y):
        return tuple(sum(x[a]*y[b] for a,b in terms) for terms in self.products)

    def diagonal(self,x,v,divide=False):
        out = list(x)
        for k,(a,c) in enumerate(self.indices):
            if a and c:
                j = k-self.L-2
                out[k] += v*(out[j] if divide else x[j])
        return tuple(out)


def coefficient_table(N,q,R):
    table = {(0,0):R.one, (1,1):R.one}
    for j in range(1,N):
        f = q**(j-1)
        b = tuple(((q**j-1)//(q-1))*f**(a+c) if max(a,c)<=1 else 0 for a,c in R.indices)
        if j>1:
            b = R.diagonal(b,-q**(j-2))
            b = R.diagonal(b,q**(2*j-3),True)
        b = R.diagonal(b,q**(2*j-1),True)
        for k in range((j+1)%2,j+2,2):
            x = table.get((j,k-1),R.zero)
            y = R.mul(b,table.get((j-1,k),R.zero))
            table[j+1,k] = tuple(a+s for a,s in zip(x,y))
    return table


def run(N, max_rank, trials, q, L, seed):
    R = Truncation(L)
    tab = coefficient_table(N,q,R)
    rng = random.Random(seed)
    tested = 0
    for p in [0,1]:
        available = tuple(range(p,N+1,2))
        # Laplace along the last column for flag minors sharing a row subset.
        @lru_cache(maxsize=50000)
        def det(rows):
            if not rows:
                return R.one
            k = p+2*(len(rows)-1)
            acc = list(R.zero)
            for i,r in enumerate(rows):
                if r >= k:
                    value = R.mul(det(rows[:i]+rows[i+1:]),tab[r,k])
                    s = (-1)**(len(rows)-1-i)
                    for h,v in enumerate(value):
                        acc[h] += s*v
            return tuple(acc)

        for m in range(1,min(max_rank,len(available))+1):
            sets = {tuple(sorted(rng.sample(available,m))) for _ in range(trials)}
            for gap in [1,2,3]:
                sets.update(available[i:i+m*gap:gap]
                            for i in range(len(available)-(m-1)*gap))
            for rows in sorted(sets):
                num = det(rows)
                for e in denominator(rows):
                    num = R.diagonal(num,-q**e)
                if min(num)<0:
                    h = next(i for i,v in enumerate(num) if v<0)
                    print(json.dumps(dict(q=q, rows=rows, AC=R.indices[h], value=num[h])),flush=True)
                    return False
                tested += 1
        det.cache_clear()
    print(json.dumps(dict(q=q, cap_A=L,cap_C=L,max_row=N,max_rank=max_rank,
                          trials=trials,seed=seed,blocks=tested,negative=0)),flush=True)
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--N",type=int,default=48)
    ap.add_argument("--rank",type=int,default=6)
    ap.add_argument("--trials",type=int,default=20)
    ap.add_argument("--cap",type=int,default=2)
    ap.add_argument("--q",type=int,nargs="+",default=[2,5])
    ap.add_argument("--seed",type=int,default=2729)
    args = ap.parse_args()
    for q in args.q:
        if not run(args.N,args.rank,args.trials,q,args.cap,args.seed):
            raise SystemExit(1)
