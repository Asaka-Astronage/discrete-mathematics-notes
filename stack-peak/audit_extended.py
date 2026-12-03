"""Small independent tests of the ballot formula, four-coordinate projection and C comparison."""
import argparse
from fractions import Fraction
from itertools import permutations
from math import factorial
from random import Random
import json
from pathlib import Path

from laminar_search import polynomial
from matchings import gamma, unpack
from profiles import Encoding
from tail_bounds import decode, falling
from three_descents import high


def tail_coefficients():
    total=0
    for m in range(1,6):
        enc=Encoding(2*m)
        for w in permutations(range(1,m+1)):
            terms=decode(enc.for_word(w),enc)
            for h in range(11):
                pi=w+tuple(range(m+1,m+h+1))
                reference=gamma(pi)
                for j in range((len(pi)-1)//2+1):
                    u=len(pi)-1-2*j
                    p=sum((a+1)*f*falling(j+1,b)*falling(j,b+a)*falling(u,m-1-a-2*b)
                          for a,b,f in terms)
                    den=factorial(j+1)*factorial(j)*factorial(u)
                    value,rem=divmod(p*factorial(h),den)
                    assert rem==0 and value==(reference[j] if j<len(reference) else 0)
                    total+=1
    return total


def four_coordinates():
    rng=Random(39013)
    tested=0
    for form in ('balanced','comb'):
        for _ in range(45):
            shifts=[rng.randrange(8) for _ in range(4)]
            weights=[rng.randrange(5) for _ in range(3)]
            a,b,c,d=shifts; x,y,z=weights
            if form=='balanced':
                parents=[-1,0,1,1,0,4,4]
                copies=[z,x,a,b,y,c,d]; atoms=[0,0,1,1,0,1,1]
            else:
                parents=[-1,0,1,2,2,1,0]
                copies=[z,y,x,a,b,c,d]; atoms=[0,0,0,1,1,1,1]
            ref=polynomial(parents,copies,atoms)
            e=sum(shifts)+sum(weights)
            value=high(form,shifts,weights)
            target=[ref[(e-u)//2] if u<=e and (e-u)%2==0 and (e-u)//2<len(ref)
                    else 0 for u in range(12)]
            i=next(i for i,x in enumerate(target) if x)
            assert value[i]>0 and all(x*value[i]==y*target[i] for x,y in zip(target,value))
            tested+=1
    return tested


def compare_all_small_last_ratios():
    # Independent all-permutation forest grammar; the first nonzero degree is
    # the descent number of the image by (28). Compare the four-parameter minima.
    records=[json.loads(line) for line in Path(__file__).with_name('four_small.jsonl').read_text().splitlines()]
    upper=18
    enc=Encoding(upper)
    states=[set(),{1}]
    seen=0
    for n in range(2,upper+1):
        mask=enc.mask(n)
        current={enc.root(x) & mask for x in states[-1]}
        for i in range(1,n//2+1):
            short={p & (mask>>enc.stride) for p in states[i]}
            long={p & (mask>>enc.stride) for p in states[n-i]}
            current.update(enc.product(a,b) & mask for a in short for b in long)
        states.append(current)
        if n<7:continue
        smallest=None
        j=(n-1)//2-1
        for val in {s & enc.low for s in current}:
            co=unpack(val,enc.w)
            if len(co)<=j+1 or next((i for i,c in enumerate(co) if c),-1)!=3:
                continue
            if co[j-1]*co[j+1]:
                r=Fraction(co[j]**2,co[j-1]*co[j+1])
                smallest=r if smallest is None else min(r,smallest)
        assert (str(smallest) if smallest else None)==records[n-7].get('min_last_ratio'),n
        seen+=1
    return seen


def native_digit_width():
    from context_native import evaluate
    enc=Encoding(40)
    q=2**40
    def packed(coeff):
        return sum(v<<(i*enc.w) for i,v in enumerate(coeff))
    # These two outcomes are both reversed by wrapping the squares to 64 bits.
    assert evaluate([(1,)],{packed((q-1,q,q+1))},enc,1)==1
    try:
        evaluate([(1,)],{packed((q,q-1,q))},enc,1)
    except ValueError as failure:
        assert 'linear_form' in failure.args[0]
    else:
        raise AssertionError('missed a strict violation in a synthetic state')
    return 2


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--native',action='store_true')
    args=cli.parse_args()
    result=dict(ballot_coefficients=tail_coefficients(),four_coordinate_models=four_coordinates())
    result["four_coordinate_exhaustive_minima"]=compare_all_small_last_ratios()
    if args.native: result['native_128bit_cases']=native_digit_width()
    print(json.dumps(result))
