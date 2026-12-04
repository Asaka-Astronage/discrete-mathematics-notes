"""Compare bounded and exhaustive projections in four planar Bernoulli examples."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd, prod
from random import Random
from pfr_kit import H, doubling

rng = Random(1)
for dimension, probability in [(4, .1), (6, .1), (6, .05), (8, .05)]:
    columns = [(rng.randint(-200, 200), rng.randint(-200, 200)) for _ in range(dimension)]
    law = defaultdict(float)
    for bits in product((0, 1), repeat=dimension):
        x, y = (sum(bit * col[i] for bit, col in zip(bits, columns)) for i in (0, 1))
        law[x, y] += prod(probability if bit else 1 - probability for bit in bits)
    normals = set()
    for (x, y), (u, v) in combinations(law, 2):
        a, b = y-v, u-x
        divisor = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            divisor = -divisor
        normals.add((a//divisor, b//divisor))
    baseline = H(law)
    bounded = unrestricted = baseline
    best = None
    for a, b in sorted(normals):
        projection = defaultdict(float)
        for (x, y), mass in law.items():
            projection[a*x + b*y] += mass
        entropy = H(projection)
        if max(abs(a), abs(b)) <= 30:
            bounded = min(bounded, entropy)
        if entropy < unrestricted:
            unrestricted, best = entropy, (a, b)
    print(f"D={dimension} p={probability} increment={doubling(law):.4f} "
          f"bounded={bounded:.4f} all={unrestricted:.4f} normal={best}")
