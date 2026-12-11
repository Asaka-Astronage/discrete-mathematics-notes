"""Enumerate five full parity classes, then encode the remaining 18 queens."""
from functools import lru_cache
from itertools import combinations, permutations, product

from generate import Formula


def ten(emit):
    points = list(product(range(5), repeat=3))
    index = {point: i for i, point in enumerate(points)}
    parity = list(product(range(2), repeat=3))

    def crt(point, bits):
        return tuple(a + 5 * ((b - a) % 2) for a, b in zip(point, bits))

    attacks = {tuple(k * x % 10 for x in direction)
               for direction in product((-1, 0, 1), repeat=3) for k in range(1, 10)}
    # CRT identifies each parity class with the same 125 residues. XOR gives
    # the relative parity of two classes, so eight neighborhood tables suffice.
    blocked = {}
    for group, bits in enumerate(parity):
        for i, point in enumerate(points):
            origin = crt(point, parity[0])
            blocked[group, i] = sum(
                1 << j for j, q in enumerate(points)
                if tuple((u-v) % 10 for u, v in zip(crt(q, bits), origin)) in attacks
            )

    def seven_sets(selected, remaining):
        if len(selected) == 7:
            yield tuple(selected)
            return
        while remaining.bit_count() >= 7 - len(selected):
            bit = remaining & -remaining
            remaining ^= bit
            i = bit.bit_length() - 1
            yield from seven_sets(selected + [i], remaining & ~blocked[0, i])

    universe = (1 << len(points)) - 1
    rooted = list(seven_sets([0], universe & ~blocked[0, 0] & ~1))
    assert len(rooted) == 5712
    for pattern in rooted:
        unavailable = sum(1 << i for i in pattern)
        for i in pattern:
            unavailable |= blocked[0, i]
        assert unavailable == universe  # An eight-set could be translated to the origin.

    def translate(pattern, shift):
        return tuple(sorted(index[tuple((a+b) % 5 for a, b in zip(points[i], shift))]
                            for i in pattern))

    patterns = sorted({translate(pattern, shift) for pattern in rooted for shift in points})
    unseen = set(rooted)
    representatives = []
    while unseen:
        pattern = min(unseen)
        representatives.append(pattern)
        for perm in permutations(range(3)):
            for unit in (1, 2):
                for signs in product((-1, 1), repeat=3):
                    image = [index[tuple((unit*s*points[i][j]) % 5 for s, j in zip(signs, perm))]
                             for i in pattern]
                    for i in image:
                        unseen.discard(translate(image, tuple(-x for x in points[i])))
    assert (len(patterns), len(representatives)) == (102000, 12)
    print('rooted size-seven sets', len(rooted), 'all', len(patterns),
          'orbit reps', len(representatives), flush=True)

    # Each incidence mask indexes every seven-set containing this point.
    raw = [bytearray((len(patterns)+7)//8) for _ in points]
    for j, pattern in enumerate(patterns):
        for i in pattern:
            raw[i][j//8] |= 1 << (j%8)
    incidence = [int.from_bytes(row, 'little') for row in raw]
    blocked_patterns = {}
    for key, mask in blocked.items():
        value = 0
        while mask:
            bit = mask & -mask
            mask ^= bit
            value |= incidence[bit.bit_length()-1]
        blocked_patterns[key] = value

    @lru_cache(maxsize=20000)
    def bans(group, pattern):
        cells = sets = 0
        for i in pattern:
            cells |= blocked[group, i]
            sets |= blocked_patterns[group, i]
        return cells, sets

    def visit(domains, remaining, parent):
        nonlocal leaves
        if not domains:
            leaves += 1
            cells = [crt(points[i], parity[g]) for g, mask in remaining.items()
                     for i in range(len(points)) if (mask >> i) & 1]
            residual = Formula(cells, 10, attacks)
            residual.at_least(list(residual.ids.values()), 18)
            offset = combined.nv
            for clause in residual.clauses:
                combined.clauses.append([-parent] + [x+offset if x>0 else x-offset for x in clause])
            combined.nv += residual.nv
            return
        group = min(domains, key=lambda g: domains[g].bit_count())
        choices = domains[group]
        children = []
        while choices:
            bit = choices & -choices
            choices ^= bit
            pattern = patterns[bit.bit_length()-1]
            combined.nv += 1
            child = combined.nv
            children.append(child)
            new_domains = {g: mask & ~bans(group ^ g, pattern)[1]
                           for g, mask in domains.items() if g != group}
            new_remaining = {g: mask & ~bans(group ^ g, pattern)[0]
                             for g, mask in remaining.items()}
            if sum(min(7, mask.bit_count()) for mask in new_remaining.values()) < 18:
                combined.clauses.append([-child])
            else:
                visit(new_domains, new_remaining, child)
        # Whenever the parent is active, some compatible child must be active.
        combined.clauses.append([-parent, *children])

    pool = (1 << len(patterns)) - 1
    for number, root in enumerate(representatives):
        for full in combinations(range(1, 8), 4):
            combined = Formula([], 10, set())
            combined.nv = 1
            combined.clauses = [[1]]
            leaves = 0
            domains = {g: pool & ~bans(g, root)[1] for g in full}
            remaining = {g: universe & ~bans(g, root)[0] for g in range(1, 8) if g not in domains}
            visit(domains, remaining, 1)
            emit(f'n10-{number:02}-' + ''.join(map(str, full)),
                 dict(root=root, full_classes=full, residual_branches=leaves), combined)
