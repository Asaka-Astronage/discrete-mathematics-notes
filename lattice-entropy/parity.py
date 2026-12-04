"""Finite checks of the parity identity. Natural logarithms, floating point."""
from collections import defaultdict
from math import exp, fsum, log
from random import Random

def normalize(weights):
    total = fsum(weights.values())
    return {x:w/total for x,w in weights.items() if w}

def entropy(weights):
    return -fsum(p*log(p) for p in weights.values() if p)

def measure(left,right):
    sums, diffs, parity = defaultdict(float),defaultdict(float),defaultdict(float)
    conditional = defaultdict(dict)
    for x,px in left.items():
        for y,py in right.items():
            s = tuple(a+b for a,b in zip(x,y))
            t = tuple(a-b for a,b in zip(x,y))
            w = tuple(a%2 for a in s)
            assert w == tuple(a%2 for a in t)
            mass = px*py
            sums[s] += mass
            diffs[t] += mass
            parity[w] += mass
            conditional[w][s,t] = mass
    conditioned = 0
    for w, joint in conditional.items():
        law = normalize(joint)
        rows,cols = defaultdict(float),defaultdict(float)
        for (s,t),p in law.items():
            rows[s] += p
            cols[t] += p
        conditioned += parity[w]*fsum(p*log(p/(rows[s]*cols[t])) for (s,t),p in law.items())
    mean = (entropy(left)+entropy(right))/2
    hs,hd,hp = entropy(sums)-mean,entropy(diffs)-mean,entropy(parity)
    assert abs(hs+hd-hp-conditioned) < 5e-11
    return hs,hd,hp,conditioned

def gaussian(width,center=0):
    return normalize({(x,):exp(-((x-center)/width)**2/2) for x in range(-60,61)
                      if abs(x-center)<=10*width})

def main():
    def row(name, left, right=None, factor=1):
        vals = measure(left, left if right is None else right)
        print(f'{name:24}',*(f'{factor*x:.6f}' for x in vals))
    print('distribution pair        sum distance, difference distance, parity entropy, conditional MI (nats)')
    rng = Random(1)
    for trial in range(3):
        pts = [(rng.randrange(7),rng.randrange(7)) for _ in range(12)]
        weights = defaultdict(float)
        for pt in pts:
            weights[pt] += rng.random()
        row(f'random Z2 sample {trial+1}',normalize(weights))
    for width in (1,2,4):
        # Independent axes: entropy and conditional mutual information are additive.
        q = normalize({(x,):exp(-(x/width)**2/2) for x in range(-6*width,6*width+1)})
        row(f'Gaussian grid 2D s={width}',q,factor=2)
    for size in (3,20):
        row(f'uniform interval {size}',{(x,):1/size for x in range(size)})
    row('shifted Gaussian',gaussian(.7,.3))
    row('Gaussian widths 3,5',gaussian(3),gaussian(5))
    for p in (.1,.01,.001):
        row(f'Bernoulli p={p}',{(0,):1-p,(1,):p})
    noise = normalize({(k,):exp(-(k/2)**2/2) for k in range(-15,16)})
    row('separated intervals', {(144*u+k,):p/12 for u in range(12) for (k,),p in noise.items()})

if __name__ == '__main__':
    main()
