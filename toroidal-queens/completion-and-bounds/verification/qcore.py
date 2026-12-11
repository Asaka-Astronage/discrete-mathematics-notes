"""Minimal from-scratch core for toroidal line queens (independent of Wave 1/2 code).

Conventions: board (Z/n)^d; direction = nonzero v in {-1,0,1}^d up to sign; we use the
representative whose first nonzero entry is +1.  Two cells attack iff their difference is t*v
for some t in Z/n, v a direction.  Two independent attack tests are provided:
  * attack_pair: brute force over all t in Z/n and all directions (no cleverness at all);
  * labels: unit-pivot line labels  L_v(x) = (x_j - v_j x_k)_{j != k}, k = pivot (v_k = 1).
"""
from itertools import product
import numpy as np


def directions(d):
    out = []
    for v in product((-1, 0, 1), repeat=d):
        nz = [a for a in v if a]
        if nz and nz[0] == 1:
            out.append(v)
    return out


def attack_moves(n, d):
    """Set of all nonzero attack displacements t*v mod n (brute force)."""
    S = set()
    for v in directions(d):
        for t in range(1, n):
            w = tuple((t * a) % n for a in v)
            if any(w):
                S.add(w)
    return S


def attack_pair(n, p, q, moves=None):
    diff = tuple((a - b) % n for a, b in zip(p, q))
    if not any(diff):
        return True
    if moves is not None:
        return diff in moves
    d = len(p)
    for v in directions(d):
        for t in range(1, n):
            if all((t * a) % n == x for a, x in zip(v, diff)):
                return True
    return False


def label(n, x, v):
    k = next(i for i, a in enumerate(v) if a)  # v_k = +1 by convention
    return tuple((x[j] - v[j] * x[k]) % n for j in range(len(v)) if j != k)


def independent_by_labels(n, pts):
    d = len(pts[0])
    for v in directions(d):
        if len({label(n, x, v) for x in pts}) != len(pts):
            return False
    return True


def independent_by_pairs(n, pts):
    d = len(pts[0])
    moves = attack_moves(n, d)
    P = [tuple(int(a) % n for a in x) for x in pts]
    if len(set(P)) != len(P):
        return False
    for i in range(len(P)):
        for j in range(i):
            if attack_pair(n, P[i], P[j], moves):
                return False
    return True


def line_points(n, base, v):
    return [tuple((b + t * a) % n for a, b in zip(v, base)) for t in range(n)]


def line_sums(n, X, v):
    """X: integer numpy array of shape (n,)*d.  Returns the array of sums over all v-lines,
    indexed by the slice through the pivot coordinate = 0 (each v-line meets it once)."""
    d = X.ndim
    k = next(i for i, a in enumerate(v) if a)
    acc = np.zeros_like(X)
    Y = X
    # sum_t X[x + t v]: shift by t*v and accumulate
    for t in range(n):
        shift = tuple((t * a) % n for a in v)
        acc = acc + np.roll(X, shift=[-s for s in shift], axis=tuple(range(d)))
    # acc[x] = line sum of the line through x; take representatives with x_k = 0
    idx = [slice(None)] * d
    idx[k] = 0
    return acc[tuple(idx)]
