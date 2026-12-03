"""Check coverage, signs, and agreement of the independent output files."""
import csv
from collections import Counter
from fractions import Fraction
from check_overlaps import overlap
from itertools import permutations
from math import factorial
from pathlib import Path


def rows(name):
    with Path(name).open() as stream:
        return list(csv.DictReader(stream))


def complement(a):
    return ''.join(str(len(a)+1-int(x)) for x in a)


def bound_against_counts(k, last, reps, counts):
    """Check (1) against counts, directly enumerating its survival prefixes."""
    stop = min(last, k+9)
    excluded = {}
    for m in range(k, stop-k):
        hit = Counter()
        for word in permutations(range(m)):
            targets = set()
            for start in range(m-k+1):
                w = word[start:start+k]
                # Rank tuple for this window (1-based).
                p = tuple(1 + sum(y < x for y in w) for x in w)
                targets.update((p, p[1:] + p[:1]))
            hit.update(targets)
        excluded[m] = hit
    theta = 1-Fraction(3*(k-1), factorial(k))
    error = Fraction(2*(k+1), factorial(k))
    for key in reps:
        a = tuple(map(int, key))
        b = a[-1:] + a[:-1]
        leading = overlap(a,a,1)+overlap(b,a,1)-overlap(a,b,1)-overlap(b,b,1)
        cost = sum(Fraction(factorial(k+1)*(overlap(a,b,d)+overlap(b,b,d)), factorial(k+d))
                   for d in range(2,k))
        lower = leading-(cost+error)/theta
        assert lower > 0
        for n in range(k+1,stop+1):
            m = n-k-1
            f = 1 - Fraction(excluded.get(m, {}).get(a, 0), factorial(m))
            observed = Fraction(factorial(k+1)*counts[key,n], factorial(n))
            assert f > 0 and f*lower <= observed
    return len(reps)*(stop-k)


def main():
    table = {(int(r['k']), int(r['n'])): int(r['min_difference'])
             for r in rows('table5.csv')}
    assert set(table) == {(k, n) for n in range(4, 12) for k in range(3, n)}
    small = {r['A']: r for r in rows('small_certificates.csv')}
    direct = rows('boundary_direct.csv')
    assert len(direct) == len({r['A'] for r in direct}) == 30
    for r in direct:
        a = r['A']
        ref = small[min(a, complement(a))]
        assert all(r[key] == ref[key] for key in ('min_boundary', 'smallest_type_max'))
    for k, last in [(3, 33), (4, 33), (5, 24), (6, 15), (7, 13)]:
        records = rows(f'search{k}.csv')
        all_a = {''.join(map(str, p)) for p in permutations(range(1,k+1))}
        reps = {a for a in all_a if a < complement(a)}
        counts = {(r['A'], int(r['n'])): int(r['b_minus_a']) for r in records}
        assert set(counts) == {(a,n) for a in reps for n in range(k,last+1)}
        assert len(records) == len(counts)
        for (a,n), d in counts.items():
            assert (d == 0 if n == k else d > 0)
            if k <= 5 and n < k+8:
                assert d == int(small[a][f'delta_k_plus_{n-k}'])
        assert k > 5 or all(r['boundary_certificate'] == '1'
                            for r in records if r['n'] == '8')
        for n in range(k+1, 12):
            assert min(counts[a,n] for a in reps) == table[k,n]
        if k >= 5:
            cells = bound_against_counts(k, last, reps, counts)
            print(f'  Inequality (1) holds in {cells} exact representative/time checks.')
        print(f'k={k}: {factorial(k)} patterns, {k+1}..{last}, '
              f'min at n=12: {min(counts[a,12] for a in reps)}, '
              f'min at n={last}: {min(counts[a,last] for a in reps)}')
    print('All coverage, sign, and cross-implementation checks passed.')


if __name__ == '__main__':
    main()
