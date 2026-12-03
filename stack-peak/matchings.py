"""Exact matching, stack-sorting and binary-tree enumerators. Positions are 0-based."""
from functools import cache


def stack_sort(word):
    if not word:
        return ()
    i = word.index(max(word))
    return stack_sort(word[:i]) + stack_sort(word[i+1:]) + (word[i],)


def peaks(word):
    return sum(a < b > c for a, b, c in zip(word, word[1:], word[2:]))


def packing_width(n):
    # A matching is determined by its word over (left, right, unmatched).
    # Thus even the sum of all coefficients is bounded by 3**(n-1).
    return (3 ** (n - 1)).bit_length()


def unpack(value, width):
    mask = (1 << width) - 1
    coeff = []
    while value:
        coeff.append(value & mask)
        value >>= width
    return tuple(coeff)


def gamma(pi):
    """Section 3.1 directly. Digits in base 2**width represent coefficients."""
    n = len(pi)
    width = packing_width(n)
    desc = [a > b for a, b in zip(pi, pi[1:])]

    @cache
    def interval(left, stop):
        if left >= stop:
            return 1
        result = 0 if desc[left] else interval(left + 1, stop)
        for b in range(left + 1, stop):
            if not desc[b] and pi[left] < pi[b + 1]:
                result += (interval(left + 1, b) * interval(b + 1, stop)) << width
        return result

    result = unpack(interval(0, n - 1), width)
    interval.cache_clear()
    return result


def gamma_tree(pi):
    """Postorder root split. A unary node has one orientation after quotienting."""
    n = len(pi)
    width = packing_width(n)

    @cache
    def trees(left, stop):
        if pi[stop - 1] != max(pi[left:stop]):
            return 0
        if stop - left == 1:
            return 1
        split_sum = sum(trees(left, split) * trees(split, stop - 1)
                        for split in range(left + 1, stop - 1))
        return trees(left, stop - 1) + (split_sum << width)

    result = unpack(trees(0, n), width)
    trees.cache_clear()
    return result


def check_lc(coeff):
    for j in range(1, len(coeff) - 1):
        if coeff[j] ** 2 < coeff[j - 1] * coeff[j + 1]:
            raise ValueError(f"log-concavity failure at {j}: {coeff}")
