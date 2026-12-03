"""Maximize the size of an entry that subsequently decreases, divided by max|U|."""

import argparse
import json
from fractions import Fraction
from search import construct, score, np


def optimize(size, seed, rounds, population):
    rng = np.random.default_rng(seed)
    levels = np.array([-1000, -500, -414, -400, -333, -200, -60, 0, 60,
                       200, 333, 400, 414, 500, 1000])
    width = size - 1
    best = -1.
    evaluations = 0
    for step in range(rounds):
        if step % 40 == 0:
            trees = rng.choice(levels, (population, width))
        else:
            trees = elite[rng.integers(len(elite), size=population)].copy()
            mask = rng.random(trees.shape) < rng.choice([1/width, 0.12, 0.3],
                                                         (population, 1))
            resets = rng.random(trees.shape) < 0.55
            perturb = rng.integers(-80, 81, trees.shape)
            change = np.where(resets, rng.choice(levels, trees.shape), trees + perturb)
            trees = np.where(mask, np.clip(change, -1000, 1000), trees)
        scores = []
        for block in np.array_split(trees, max(1, population//64)):
            t = block/1000.
            matrix = construct((1-t*t)/(1+t*t), 2*t/(1+t*t))
            scores.extend(score(matrix, transient=True))
        scores = np.asarray(scores)
        evaluations += len(scores)
        order = np.argsort(-scores, kind="stable")
        if scores[order[0]] > best:
            best = float(scores[order[0]])
            best_tree = trees[order[0]].copy()
        if best > 1.00000001:
            break
        ordered = trees[order]
        _, distinct = np.unique(ordered, axis=0, return_index=True)
        elite = ordered[np.sort(distinct)[:max(4, population//12)]]
    return dict(size=size, seed=seed, evaluations=evaluations, ratio=best,
                tree=[str(Fraction(int(v), 1000)) for v in best_tree])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, required=True)
    parser.add_argument("--seed", type=int, default=261010481)
    parser.add_argument("--rounds", type=int, default=400)
    parser.add_argument("--population", type=int, default=768)
    print(json.dumps(optimize(**vars(parser.parse_args())), indent=2))
