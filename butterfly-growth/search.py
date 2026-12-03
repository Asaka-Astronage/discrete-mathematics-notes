"""Enumerate a finite rational-angle alphabet or sample it; GEPP in batches."""

import argparse
import itertools
import json
from fractions import Fraction

from reproduce import np


def construct(c, s):
    batch, nodes = c.shape
    width = (nodes + 1) // 2
    blocks = np.ones((batch, nodes + 1, 1, 1))
    while width:
        part = slice(width - 1, 2 * width - 1)
        x, y = c[:, part, None, None], s[:, part, None, None]
        left, right = blocks[:, ::2], blocks[:, 1::2]
        top = np.concatenate((x*left, y*right), axis=3)
        bottom = np.concatenate((-y*left, x*right), axis=3)
        blocks = np.concatenate((top, bottom), axis=2)
        width //= 2
    return blocks[:, 0]


def score(matrix, transient=False):
    batch, size, _ = matrix.shape
    ix = np.arange(batch)
    peak = (np.zeros(batch) if transient else np.abs(matrix).max(axis=(1, 2)))
    for k in range(size - 1):
        pivot = k + np.abs(matrix[:, k:, k]).argmax(axis=1)
        matrix[ix, k], matrix[ix, pivot] = matrix[ix, pivot], matrix[ix, k].copy()
        factors = matrix[:, k+1:, k] / matrix[:, k, k, None]
        tail = matrix[:, k+1:, k+1:]
        if transient:
            before = np.abs(tail)
        tail -= factors[:, :, None] * matrix[:, k, None, k+1:]
        matrix[:, k+1:, k] = 0
        if transient:
            declining = before > np.abs(tail) + 1e-7
            step_max = np.max(before, where=declining, initial=0., axis=(1, 2))
        else:
            step_max = np.abs(tail).max(axis=(1, 2))
        peak = np.maximum(peak, step_max)
    return peak / np.abs(matrix).max(axis=(1, 2))


def run(size, alphabet, mode, samples, seed, batch_size):
    if size < 2 or size & (size-1):
        raise ValueError("size must be a power of two >= 2")
    values = [Fraction(x) for x in alphabet.split(",")]
    if len(set(values)) != len(values):
        raise ValueError("repeated parameter")
    cosines = np.array([float((1-x*x)/(1+x*x)) for x in values])
    sines = np.array([float(2*x/(1+x*x)) for x in values])
    if mode == "grid":
        total = len(values)**(size-1)
        sequences = itertools.product(range(len(values)), repeat=size-1)
    else:
        total = samples
        rng = np.random.Generator(np.random.PCG64(seed))
    failures = 0
    best_ratio = 0.
    best_tree = None
    for start in range(0, total, batch_size):
        count = min(total-start, batch_size)
        indices = (np.array(list(itertools.islice(sequences, count))) if mode == "grid"
                   else rng.integers(len(values), size=(count, size-1)))
        matrices = construct(cosines[indices], sines[indices])
        ratios = score(matrices)
        failures += int(np.count_nonzero(ratios > 1 + 1e-10))
        j = ratios.argmax()
        if ratios[j] > best_ratio:
            best_ratio = float(ratios[j])
            best_tree = [str(values[i]) for i in indices[j]]
    return dict(size=size, alphabet=alphabet, mode=mode, tested=total, seed=seed,
                above_tolerance=failures, maximum_ratio=best_ratio, tree=best_tree)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, required=True)
    parser.add_argument("--alphabet", default="0,2/5,-2/5")
    parser.add_argument("--mode", choices=("grid", "sample"), default="grid")
    parser.add_argument("--samples", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=261010481)
    parser.add_argument("--batch-size", type=int, default=128)
    print(json.dumps(run(**vars(parser.parse_args())), indent=2))
