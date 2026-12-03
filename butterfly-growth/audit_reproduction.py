"""Audit a selected 512-order draw by entry products, Proposition 4 and a Schur complement."""

import argparse
import json
from reproduce import butterfly, gepp, np


def entries(angles):
    """Follow each column path from the root, multiplying the row-selected weights."""
    size = len(angles) + 1
    rows = np.arange(size)[:, None]
    cols = np.arange(size)[None, :]
    a = np.ones((size, size))
    for depth in range(size.bit_length() - 1):
        mask = (size // 2) >> depth
        angle = angles[(1 << depth) - 1 + cols // (2 * mask)]
        c, s = np.cos(angle), np.sin(angle)
        a *= np.where(rows & mask, np.where(cols & mask, c, -s),
                      np.where(cols & mask, s, c))
    return a


def block_lu(angles, node=0):
    """Use only two child factorizations and a triangular system, with signed scales."""
    if node >= len(angles):
        eye = np.ones((1, 1))
        return eye, np.array([0]), eye, eye
    a, p, left_l, left_u = block_lu(angles, 2 * node + 1)
    d, q, right_l, right_u = block_lu(angles, 2 * node + 2)
    c, s = np.cos(angles[node]), np.sin(angles[node])
    m = len(a)
    matrix = np.block([[c*a, s*d], [-s*a, c*d]])
    if abs(c) >= abs(s):
        perm, h, b, multiplier, tail = np.r_[p, m+q], c, s, -s/c, 1/c
    else:
        perm, h, b, multiplier, tail = np.r_[m+p, q], -s, c, -c/s, 1/s
    zero = np.zeros_like(a)
    cross_l = multiplier * left_l[np.argsort(p)[q]]
    cross_u = b * np.linalg.solve(left_l, d[p])
    lower = np.block([[left_l, zero], [cross_l, right_l]])
    upper = np.block([[h*left_u, cross_u], [zero, tail*right_u]])
    return matrix, perm, lower, upper


def audit(size, seed, trial):
    rng = np.random.Generator(np.random.PCG64(seed))
    for _ in range(trial):
        angles = rng.uniform(0, 2*np.pi, size - 1)
    direct = butterfly(angles)
    path_matrix = entries(angles)
    construction_err = np.abs(direct - path_matrix).max()
    peak, k, order = gepp(direct)
    _, p, lower, upper = block_lu(angles)
    b = path_matrix[p]
    schur = b[k:, k:].copy()
    if k:
        schur -= b[k:, :k] @ np.linalg.solve(b[:k, :k], b[:k, k:])
    peak_check = max(np.abs(schur).max(), np.abs(upper[:k]).max(initial=0))
    errors = dict(construction=construction_err, lu=np.abs(lower @ upper - b).max(),
                  orthogonality=np.abs(b @ b.T - np.eye(size)).max(),
                  U=np.abs(direct-upper).max(), peak=abs(peak_check-peak))
    if not np.array_equal(p, order) or max(errors.values()) > 1e-10:
        raise ArithmeticError(errors)
    return dict(trial=trial, size=size, seed=seed, max_abs_errors=errors,
                U_max=np.abs(upper).max(), last=abs(upper[-1, -1]),
                peak_step=k, stage_max=peak_check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=int)
    parser.add_argument("--size", type=int, default=512)
    parser.add_argument("--seed", type=int, default=261010481)
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
