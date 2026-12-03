"""Seeded exact tests on stack images, block families, and local mutations."""
import argparse
from fractions import Fraction
import json
import random

from matchings import check_lc, gamma, gamma_tree, stack_sort
from profiles import Encoding


def make_candidate(n, kind, rng):
    base = list(range(1, n + 1))
    if kind == 'image':
        rng.shuffle(base)
        pi = stack_sort(tuple(base))
        for _ in range(rng.randrange(4)):
            pi = stack_sort(pi)
        return pi
    if kind == 'blocks':
        # Skew sum of increasing runs, with unequal lengths and a closing tail.
        tail = rng.randint(max(2, n//8), 2*n//3)
        length = n-tail
        splits = sorted(rng.sample(range(1, length), rng.randint(1, min(tail, length-1))))
        prefix = []
        for lo, hi in zip([0]+splits, splits+[length]):
            prefix.extend(range(length-hi+1, length-lo+1))
        return tuple(prefix + base[length:])
    if kind == 'descents':
        # Descending runs of independently chosen lengths, with ascending value ranges.
        breaks = sorted(rng.sample(range(1, n), rng.randint(1, n-1)))
        pi = []
        for lo, hi in zip([0]+breaks, breaks+[n]):
            pi.extend(reversed(base[lo:hi]))
        # Produce a certified image, then occasionally disorder its prefix.
        word = stack_sort(tuple(pi))
        return mutate(word, rng) if rng.randrange(3) == 0 else word
    if kind == 'layered':
        # Interleave skew sums and new maxima, balancing or unbalancing the splits.
        def grow(k):
            if k == 1:
                return (1,)
            if k == 2 or rng.randrange(5) < 3:
                return grow(k-1) + (k,)
            a = rng.randint(1,k-1)
            return tuple(x+k-a for x in grow(a)) + grow(k-a)
        return grow(n-1) + (n,)
    raise ValueError(kind)


def mutate(pi, rng):
    values = list(pi)
    i, j = sorted(rng.sample(range(len(pi)-1), 2))
    choice = rng.randrange(4)
    if choice == 0:
        values[i], values[j] = values[j], values[i]
    elif choice == 1:
        values[i:j+1] = reversed(values[i:j+1])
    elif choice == 2:
        values.insert(j, values.pop(i))
    else:
        values.insert(i, values.pop(j))
    return tuple(values)


def scores(coeff):
    if not coeff:
        return None
    d = next(i for i,c in enumerate(coeff) if c)
    end = len(coeff) - 1
    if end - d < 2:
        return None
    raw = []
    normalized = []
    for j in range(d+1,end):
        assert coeff[j] > 0
        r = Fraction(coeff[j]**2, coeff[j-1]*coeff[j+1])
        order = Fraction((j-d+1)*(end-j+1), (j-d)*(end-j))
        raw.append((r,j))
        normalized.append((r/order,j))
    return min(raw), min(normalized), (raw[0][0],d+1)


def run(n, per_kind, local_steps, seed):
    rng = random.Random(seed)
    encoding = Encoding(n)
    best = [None]*3
    verified = 0

    def test(pi, crosscheck=False):
        nonlocal verified
        coeff = encoding.coeff(encoding.for_word(pi))
        if crosscheck:
            assert coeff == gamma(pi) == gamma_tree(pi), pi
            verified += 1
        try:
            check_lc(coeff)
        except ValueError:
            print(json.dumps(dict(failure=pi,coeff=coeff)), flush=True)
            raise
        result = scores(coeff)
        if result:
            for k,(value,j) in enumerate(result):
                if best[k] is None or value < best[k][0]:
                    best[k] = value, j, pi, coeff
        return bool(coeff), result

    for kind in ('image', 'blocks', 'descents', 'layered'):
        nonempty = measured = 0
        for i in range(per_kind):
            yes, result = test(make_candidate(n, kind, rng), i < 2)
            nonempty += yes
            measured += result is not None
        print(json.dumps(dict(n=n, seed=seed, family=kind, trials=per_kind,
                              nonempty=nonempty, comparable=measured)), flush=True)
    for k, label in enumerate(('raw','newton','first')):
        if best[k] is None:
            continue
        pi = best[k][2]
        current = best[k][0]
        nonempty = measured = 0
        for i in range(local_steps):
            candidate = mutate(pi,rng)
            yes,result = test(candidate,i == 0)
            nonempty += yes
            measured += result is not None
            if result and (result[k][0] <= current or rng.randrange(20) == 0):
                pi,current = candidate,result[k][0]
            if i % 53 == 52:
                pi,current = best[k][2],best[k][0]
        print(json.dumps(dict(n=n,seed=seed,family='local-'+label,trials=local_steps,
                              nonempty=nonempty,comparable=measured)), flush=True)
    for label, record in zip(('raw','newton','first'),best):
        if record:
            value, j, pi, coeff = record
            assert gamma(pi) == gamma_tree(pi) == coeff
            verified += 1
            print(json.dumps(dict(n=n,seed=seed,objective=label,ratio=str(value),
                                  j=j,pi=pi,gamma=coeff)), flush=True)
    print(json.dumps(dict(n=n, seed=seed, independent_checks=verified)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('--per-kind',type=int,default=300)
    parser.add_argument('--local-steps',type=int,default=300)
    parser.add_argument('--seed',type=int,default=20261129)
    args = parser.parse_args()
    run(args.n,args.per_kind,args.local_steps,args.seed)
