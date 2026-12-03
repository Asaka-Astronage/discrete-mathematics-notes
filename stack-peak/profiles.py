"""Exhaustive search on exact postorder forest polynomials, with a target-size cutoff."""
import argparse
from fractions import Fraction
import json
import time

from matchings import check_lc, gamma, packing_width, unpack


class Encoding:
    def __init__(self, target):
        self.n = target
        self.w = packing_width(target)
        # h = number of trees minus one; z counts binary vertices.
        self.stride = self.w * ((target - 1) // 2 + 1)
        self.low = (1 << self.stride) - 1

    def mask(self, size):
        # h above target-size cannot fall to zero in the remaining vertices.
        max_height = min(size - 1, self.n - size)
        return (1 << ((max_height + 1) * self.stride)) - 1

    def root(self, value):
        # New largest vertex takes zero, one, or two terminal trees.
        return (value << self.stride) + value + ((value >> self.stride) << self.w)

    def product(self, left, right):
        return (left * right) << self.stride

    def coeff(self, value):
        return unpack(value & self.low, self.w)

    def for_word(self, word):
        if len(word) == 1:
            return 1
        split = word.index(max(word)) + 1
        if split == len(word):
            value = self.root(self.for_word(word[:-1]))
        else:
            value = self.product(self.for_word(word[:split]), self.for_word(word[split:]))
        return value & self.mask(len(word))


def exhaustive(n, state_limit):
    enc = Encoding(n)
    states = [set(), {1}]
    for size in range(1, n + 1):
        start = time.monotonic()
        if size > 1:
            mask = enc.mask(size)
            current = {enc.root(p) & mask for p in states[size-1]}
            # Truncate both operands before the multiplication, which raises height.
            submask = mask >> enc.stride
            if not submask:
                current.add(0)
            else:
                for i in range(1, size // 2 + 1):
                    lefts = {p & submask for p in states[i]}
                    rights = {p & submask for p in states[size-i]}
                    for a in lefts:
                        if a == 0:
                            current.add(0)
                            continue
                        for b in rights:
                            current.add(enc.product(a,b) & mask)
                        if len(current) > state_limit:
                            raise SystemExit(f"state limit at size {size}")
            states.append(current)
        gammas = {p & enc.low for p in states[size]}
        best = None
        for packed in gammas:
            coeff = unpack(packed, enc.w)
            check_lc(coeff)
            for j in range(1, len(coeff) - 1):
                if coeff[j-1] and coeff[j+1]:
                    ratio = Fraction(coeff[j]**2, coeff[j-1]*coeff[j+1])
                    if best is None or ratio < best[0]:
                        best = (ratio, j, coeff)
        print(json.dumps(dict(target=n, n=size, profiles=len(states[size]),
                              distinct_nonzero=len(gammas-{0}),
                              min_ratio=str(best[0]) if best else None,
                              min_at=best[1:] if best else None,
                              seconds=round(time.monotonic()-start,2))), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('target', type=int)
    parser.add_argument('--state-limit', type=int, default=350000)
    args = parser.parse_args()
    exhaustive(args.target, args.state_limit)
