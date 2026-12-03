"""Exact, full-boundary certificate for all n at k=3,4,5 (standard library)."""
import csv
import sys
from itertools import permutations


def order(word):
    return tuple(sorted(range(len(word)), key=word.__getitem__))


def transitions(k, steps):
    """Fix all k-1 initial letters and condition on their ranks among k-1+h."""
    layers = []
    previous = {}
    for h in range(1, steps + 1):
        size = k - 1 + h
        states = list(permutations(range(size), k - 1))
        edges = []
        for old in states:
            choices = []
            for new in range(size):
                if new in old:
                    continue
                window = old + (new,)
                label = order(window)
                # Drop oldest value, then close the gap in the alphabet.
                shorter = tuple(x - (x > old[0]) for x in window[1:])
                choices.append((label, previous[shorter] if h > 1 else 0))
            edges.append(choices)
        layers.append(edges)
        previous = {state: i for i, state in enumerate(states)}
    return layers, [order(state) for state in states]


def certify(k, h=8):
    layers, boundary_types = transitions(k, h)
    for a in permutations(range(1, k + 1)):
        if a > tuple(k + 1 - x for x in a):
            continue
        b = (a[-1],) + a[:-1]
        label_a, label_b = order(a), order(b)
        values = []
        initial = []
        for i, edges in enumerate(layers, start=1):
            if i == 1:
                values = [int(row[0][0] == label_b) - int(row[0][0] == label_a)
                          for row in edges]
            else:
                values = [sum(values[target] for label, target in row
                              if label != label_a and label != label_b)
                          for row in edges]
            initial.append(sum(values))
        # Sum ranges over all ordered choices of the first k-1 ranks of a
        # permutation of length k-1+i, each with i! possible completions.
        assert initial[0] == 0 and min(initial[1:]) > 0
        highest = {}
        for kind, count in zip(boundary_types, values):
            highest[kind] = max(highest.get(kind, count), count)
        assert min(values) >= 0 and min(highest.values()) > 0
        yield (k, ''.join(map(str, a)), h, len(values), min(values),
               min(highest.values()), *initial)


if __name__ == '__main__':
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['k', 'A', 'h', 'boundary_states', 'min_boundary',
                     'smallest_type_max', *(f'delta_k_plus_{j}' for j in range(8))])
    for length in (3, 4, 5):
        writer.writerows(certify(length))
