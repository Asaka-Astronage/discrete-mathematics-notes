"""Repeat the iid-angle experiment with unblocked, binary64 GEPP (NumPy)."""

import argparse
import json
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
            "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np


def butterfly(angles):
    """Angles in breadth-first order. Construct (3) from the leaves up."""
    size = len(angles) + 1
    blocks = np.ones((size, 1, 1))
    width = size // 2
    while width:
        level = angles[width - 1:2 * width - 1, None, None]
        c, s = np.cos(level), np.sin(level)
        left, right = blocks[::2], blocks[1::2]
        top = np.concatenate((c * left, s * right), axis=2)
        bottom = np.concatenate((-s * left, c * right), axis=2)
        blocks = np.concatenate((top, bottom), axis=1)
        width //= 2
    return blocks[0]


def gepp(matrix):
    """Overwrite with U. Track all active matrices and the final row labels."""
    size = len(matrix)
    labels = np.arange(size)
    peak = np.abs(matrix).max()
    peak_step = 0
    for k in range(size - 1):
        pivot = k + np.abs(matrix[k:, k]).argmax()
        if k != pivot:
            matrix[[k, pivot]] = matrix[[pivot, k]]
            labels[[k, pivot]] = labels[[pivot, k]]
        multipliers = matrix[k+1:, k] / matrix[k, k]
        trailing = matrix[k+1:, k+1:]
        trailing -= multipliers[:, None] * matrix[k, k+1:]
        matrix[k+1:, k] = 0
        current = np.abs(trailing).max()
        if current > peak:
            peak = current
            peak_step = k + 1
    return float(peak), peak_step, labels


def proposition4(angles, index=0):
    """Predict the final permutation and absolute diagonal without elimination."""
    if index >= len(angles):
        return np.array([0]), np.ones(1)
    c, s = abs(np.cos(angles[index])), abs(np.sin(angles[index]))
    left, dleft = proposition4(angles, 2 * index + 1)
    right, dright = proposition4(angles, 2 * index + 2)
    m = len(left)
    scale = max(c, s)
    perm = (np.r_[left, right + m] if c >= s else np.r_[left + m, right])
    return perm, np.r_[scale * dleft, dright / scale]


def experiment(size, trials, seed, simple=False):
    if size < 2 or size & (size - 1) or trials < 1:
        raise ValueError("size must be a power of two >= 2 and trials positive")
    rng = np.random.Generator(np.random.PCG64(seed))
    counts = {"peak_at_last": 0, "peak_in_U": 0, "U_max_at_last": 0}
    examples = {}
    max_diag_relerr = 0.
    for trial in range(1, trials + 1):
        if simple:
            angles = np.repeat(rng.uniform(0, 2*np.pi, size.bit_length()-1),
                               2**np.arange(size.bit_length()-1))
        else:
            angles = rng.uniform(0, 2*np.pi, size - 1)
        a = butterfly(angles)
        peak, step, labels = gepp(a)
        expected_labels, expected_diag = proposition4(angles)
        if not np.array_equal(labels, expected_labels):
            raise ArithmeticError(f"Proposition 4 permutation mismatch: trial {trial}")
        diag_relerr = float(np.max(np.abs(np.abs(a.diagonal()) / expected_diag - 1)))
        max_diag_relerr = max(max_diag_relerr, diag_relerr)
        if not np.isfinite(diag_relerr) or diag_relerr > 1e-10:
            raise ArithmeticError(f"Proposition 4 diagonal mismatch: trial {trial}")
        u = float(np.abs(a).max())
        last = float(abs(a[-1, -1]))
        for key, x, y in (("peak_at_last", peak, last), ("peak_in_U", peak, u),
                          ("U_max_at_last", u, last)):
            if abs(x - y) <= 1e-12 * x:
                counts[key] += 1
            elif key not in examples:
                examples[key] = dict(trial=trial, peak=peak, U_max=u, last=last,
                                     eliminations_at_peak=step)
    return dict(size=size, trials=trials, seed=seed, simple=simple, counts=counts,
                first_mismatches=examples, max_diag_relerr=max_diag_relerr,
                comparison_reltol=1e-12, numpy=np.__version__)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=512)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=261010481)
    parser.add_argument("--simple", action="store_true")
    print(json.dumps(experiment(**vars(parser.parse_args())), indent=2))
