"""All domain permutations and all possible output permutations, grouped by fiber."""
from collections import defaultdict
from itertools import permutations
from math import factorial
import argparse
import json

from matchings import check_lc, gamma, gamma_tree, peaks, stack_sort


def check(n):
    letters = tuple(range(1, n + 1))
    length = (n - 1) // 2 + 1
    fibers = defaultdict(lambda: [0] * length)
    for word in permutations(letters):
        fibers[stack_sort(word)][peaks(word)] += 1
    total = sum(map(sum, fibers.values()))
    assert total == factorial(n)
    assert all(pi[-1] == n for pi in fibers)
    # Every image ends in n by the defining recursion, including the singleton.
    # Evaluate both DPs even on the empty fibers that end in n.
    for prefix in permutations(letters[:-1]):
        pi = prefix + (n,)
        coeff = gamma(pi)
        assert gamma_tree(pi) == coeff, pi
        counts = [((coeff[j] if j < len(coeff) else 0) << (n - 1 - 2*j))
                  for j in range(length)]
        assert counts == fibers.get(pi, [0] * length), pi
        check_lc(coeff)
    return dict(n=n, permutations=total, ending_in_max=factorial(n-1),
                images=len(fibers), empty=total-len(fibers))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-n', type=int, default=9)
    args = parser.parse_args()
    assert stack_sort((4,1,6,3,5,2)) == (1,4,3,2,5,6)
    example = (2,1,3,5,4,6,7)
    assert gamma(example) == gamma_tree(example) == (0,0,5,2)
    for n in range(1, args.max_n + 1):
        print(json.dumps(check(n)), flush=True)
