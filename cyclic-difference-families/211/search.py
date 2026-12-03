"""Enumerate H-fixed blocks and solve the exact-cover problem for five fixed rows."""
from collections import Counter
from itertools import combinations, permutations
from time import perf_counter

P = 211
H = tuple(x for x in range(1, P) if pow(x, 3, P) == 1)
SIGNED = tuple(sorted(set(H) | {P-x for x in H}))


def histogram(blocks, modulus):
    return Counter((x-y) % modulus for block in blocks for x, y in permutations(block, 2))


def small_check():
    rows = [(0, 1, 4), (0, 2, 7)]
    goal = Counter(range(1, 13))
    assert histogram(rows, 13) == goal
    for u in range(1, 13):
        for a in range(13):
            for b in range(13):
                transformed = [[(u*x+t) % 13 for x in block] for block, t in zip(rows, [a,b])]
                assert histogram(transformed[::-1], 13) == goal


def make_fixed():
    orbits = sorted({tuple(sorted(a*h % P for h in H)) for a in range(1, P)})
    classes = sorted({tuple(sorted(a*h % P for h in SIGNED)) for a in range(1, P)})
    col = {d: i for i, orbit in enumerate(classes) for d in orbit}
    rows = {}
    raw = valid = 0
    assert len(orbits) == 70 and len(classes) == 35
    for a, b in combinations(orbits, 2):
        raw += 1
        row = tuple(sorted((0,) + a + b))
        counts = histogram([row], P)
        assert counts.total() == 42
        if len(counts) != 42:
            continue
        valid += 1
        cols = Counter(col[d] for d in counts)
        assert len(cols) == 7 and set(cols.values()) == {6}
        mask = sum(1 << i for i in cols)
        rows.setdefault(mask, row)
    return classes, col, rows, raw, valid


def five_fixed(rows):
    masks = list(rows)
    by_col = [sum(1 << j for j,m in enumerate(masks) if m >> c & 1) for c in range(35)]
    conflicts = [0] * len(masks)
    for j, mask in enumerate(masks):
        for c in range(35):
            if mask >> c & 1:
                conflicts[j] |= by_col[c]

    nodes = Counter()
    def solve(missing, available, picked):
        nodes[len(picked)] += 1
        if not missing:
            return [rows[masks[j]] for j in picked]
        options = min((available & by_col[c] for c in range(35) if missing >> c & 1),
                      key=int.bit_count)
        while options:
            bit = options & -options
            j = bit.bit_length()-1
            found = solve(missing ^ masks[j], available & ~conflicts[j], picked + [j])
            if found:
                return found
            options ^= bit
    answer = solve((1 << 35)-1, (1 << len(masks))-1, [])
    return answer, sorted(nodes.items())


if __name__ == "__main__":
    start = perf_counter()
    small_check()
    classes, col, rows, raw, valid = make_fixed()
    print("H", H, "raw", raw, "valid", valid, "patterns", len(rows))
    print("five_fixed", five_fixed(rows))
    print("seconds", perf_counter()-start)
