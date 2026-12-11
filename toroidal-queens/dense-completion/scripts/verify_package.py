"""Verify the portable package with Python 3.11+ and the standard library."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import re
import sys

sys.dont_write_bytecode = True
from render_tex import make_tex

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'witnesses'
# Each specification fixes the side, dimension and claimed cardinality externally.
PACKINGS = {
    'small_2': (2, 3, 1), 'small_3': (3, 3, 1),
    'small_4': (4, 3, 4), 'small_5': (5, 3, 7),
    'packing_6_0_0_0': (6, 3, 8), 'slices_7_19': (7, 3, 19),
    'packing_8_0_0_0': (8, 3, 28), 'packing_9_0_0_0': (9, 3, 27),
    'packing_10_0_0_0': (10, 3, 52), 'maximal_11': (11, 3, 109),
    'maximal_13': (13, 3, 157), 'maximal17': (17, 3, 277),
    'packing_25_0_1_2': (25, 3, 525), 'orbitB': (25, 3, 525),
    'micro6': (25, 3, 508), 'micro7': (25, 3, 498),
    'fourdim5': (5, 4, 25), 'five_code': (5, 5, 41),
}
PERIODS = {'packing_25_0_1_2': 25, 'orbitB': 25, 'micro6': 1, 'micro7': 1}
MANIFEST_SHA = '458d868433a1c67bff5b6bb65213beda364a3113a59cae83ff277c89bbb26740'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def directions(d):
    return [v for v in product((-1, 0, 1), repeat=d)
            if next((c for c in v if c), 0) == 1]


def read_points(raw, n, d, size):
    require(len(raw) == size, 'wrong number of points')
    for point in raw:
        require(len(point) == d and all(type(x) is int and 0 <= x < n for x in point),
                f'invalid point {point}')
    points = {tuple(point) for point in raw}
    require(len(points) == size, 'duplicate point')
    return points


def attack(a, b, n):
    lengths = {min((x-y) % n, (y-x) % n) for x, y in zip(a, b) if x != y}
    return len(lengths) == 1


def label(q, v, n):
    pivot = v.index(1)
    return tuple((x-c*q[pivot]) % n for i, (x, c) in enumerate(zip(q, v)) if i != pivot)


def shift(p, v, t, n):
    return tuple((a+t*b) % n for a, b in zip(p, v))


def check_packing(name, n, d, size):
    points = read_points(json.loads((DATA / f'{name}.json').read_text()), n, d, size)
    require(all(not attack(a, b, n) for a, b in combinations(points, 2)), f'{name}: pair attack')
    used = {v: {label(q, v, n) for q in points} for v in directions(d)}
    require(all(len(lines) == size for lines in used.values()), f'{name}: repeated line')
    unit = 'point' if size == 1 else 'points'
    msg = f'{name}: {size} {unit}, all {size*(size-1)//2} pairs and {len(used)} projections'
    if name.startswith('maximal'):
        for q in product(range(n), repeat=d):
            if q not in points:
                require(any(label(q, v, n) in lines for v, lines in used.items()),
                        f'{name}: addable {q}')
        msg += ', 0 addable'
    if name in PERIODS:
        # A stabilizing translation sends the anchor to another member.
        anchor = min(points)
        candidates = [shift(q, anchor, -1, n) for q in points]
        order = sum(all(shift(q, t, 1, n) in points for q in points) for t in candidates)
        require(order == PERIODS[name], f'{name}: wrong stabilizer {order}')
        lows = Counter(tuple(x % 5 for x in q) for q in points)
        expected = {'micro6': 6, 'micro7': 7}.get(name, 5)
        require(max(lows.values()) == expected, f'{name}: low-cell maximum')
        if name == 'packing_25_0_1_2':
            require(all(shift(q, (0,1,2), 1, n) in points for q in points), 'slope-two period')
            missing = {q for q in product(range(5), repeat=3) if q not in lows}
            require(missing == {(x,y,z) for x,y,z in product(range(5), repeat=3)
                                if (z-2*y-2*x) % 5 == 2 and x != 2}, 'missing plane geometry')
        msg += f', stabilizer order {order}, largest low cell {expected}'
    print('PASS', msg)


def check_phantom(n):
    raw = json.loads((DATA / f'phantom_{n}_4.json').read_text())
    views = {tuple(v): read_points(r, n, 3, 4) for v, r in raw}
    require(len(raw) == 13 and set(views) == set(directions(3)), 'missing or duplicate view')
    common = set(product(range(n), repeat=3))
    for v, reps in views.items():
        require(len({label(q, v, n) for q in reps}) == 4, 'nonsimple view')
        common.intersection_update(shift(q, v, t, n) for q in reps for t in range(n))
    require(not common, 'phantom has a common candidate')
    for v, w in combinations(views, 2):
        # Enumerate the actual subgroup, including over composite rings.
        span = {shift(tuple(t*c for c in v), w, s, n) for t,s in product(range(n), repeat=2)}
        def histogram(view):
            return Counter(min(shift(q, delta, 1, n) for delta in span) for q in views[view])
        require(histogram(v) == histogram(w), f'incompatible views {v}, {w}')
    print(f'PASS phantom_{n}_4: 13 simple views, all 78 pair histograms, 0 common points')


def small_five():
    origin = (0,0,0)
    vertices = [q for q in product(range(5), repeat=3) if q != origin and not attack(q, origin, 5)]
    after = []
    for i, q in enumerate(vertices):
        after.append(sum(1 << j for j in range(i+1, len(vertices)) if not attack(q, vertices[j], 5)))
    counts = Counter()
    def visit(size, available):
        counts[size] += 1
        while available:
            bit = available & -available
            available ^= bit
            visit(size+1, available & after[bit.bit_length()-1])
    visit(1, (1 << len(vertices))-1)
    require(max(counts) == 7 and counts[7] == 5712, 'side-five rooted count')
    print('PASS side 5 exhaustive: 5,712 rooted maxima, 102,000 translates, maximum 7')


def small_planes(n, expected):
    grid = list(product(range(n), repeat=3))
    moves = {shift((0,0,0), v, t, n) for v in directions(3) for t in range(1,n)}
    anchor = (0,0,1)
    count = maximum = 0
    for a,b in product(range(n), repeat=2):
        def height(q):
            return (q[2]-a*q[0]-b*q[1]) % n
        if any(height(v) == 0 for v in directions(3)):
            continue
        count += 1
        blockers = [q for q in grid if not height(q) and attack(anchor,q,n)]
        require(len(blockers) == 13, 'incomplete pencil')
        overlap = Counter(shift(q, move, 1, n) for q in blockers for move in moves)
        maximum = max(maximum, max(k for q,k in overlap.items()
                                   if height(q) and q != anchor and not attack(q,anchor,n)))
    require((count,maximum) == (expected,4), f'blocker lemma at {n}')
    print(f'PASS side {n}: {count} valid slopes, compatible outsiders overlap at most {maximum}')


def manifest():
    raw = (DATA/'certs_manifest.json').read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST_SHA, 'manifest SHA-256 mismatch')
    rows = json.loads(raw)['cases']
    cases = {row['case'] for row in rows}
    expected = {f'n7-{i:02}' for i in range(11)} | {f'n8-{i:02}' for i in range(14)}
    expected |= {f'n10-{i:02}-'+''.join(map(str, s))
                 for i in range(12) for s in combinations(range(1,8),4)}
    expected |= {f'slope25-{i:02}' for i in range(16)}
    expected |= {f'period25-{v}-{i:02}' for i in range(26)
                 for v in ('0-1-7','1-1-2','1-1-3','1-1-7','1-3-4','1-3-7','1-5-7')}
    require(len(rows) == len(cases) == 643 and cases == expected, 'case coverage')
    for row in rows:
        hashes = [row['cnf_sha256'], row['lrat_sha256'], *row['gzip_sha256'].values()]
        require(len(hashes) == 4 and all(re.fullmatch('[0-9a-f]{64}', x) for x in hashes),
                'invalid digest')
        require((row['solver_exit'],row['status']) == (20,'PASS'), 'uncertified result')
    require(sum(r['proof_lines'] for r in rows) == 22063891, 'proof line count')
    require(sum(r['clauses'] for r in rows) == 26767375, 'clause count')
    print('PASS manifest SHA-256, 643 distinct expected cases, 26,767,375 clauses, 22,063,891 LRAT lines')


def lint_tex():
    src = (ROOT/'paper.tex').read_text()
    require(src == make_tex((ROOT/'PAPER.md').read_text()), 'Markdown and TeX differ')
    require(r'\documentclass[11pt]{amsart}' in src, 'document class')
    # Recognizing escaped control symbols also handles backslash runs correctly.
    tokens = re.finditer(r'\\(?:[a-zA-Z]+|.)|[{}$%#&_^]', src)
    depth = 0
    math = ''
    for token in tokens:
        ch = token[0]
        if ch == '{':
            depth += 1
        elif ch == '}':
            depth -= 1
            require(depth >= 0, 'unmatched close brace')
        elif ch in ('$', r'\['):
            if math == '$' and ch == '$':
                math = ''
            else:
                require(not math, 'nested math delimiter')
                math = ch
        elif ch == r'\]':
            require(math == r'\[', 'unpaired display delimiter')
            math = ''
        elif ch in ('_', '^'):
            require(math, 'unescaped text subscript or superscript')
        elif ch in ('%', '#'):
            raise ValueError('unexpected unescaped special character')
    require(depth == 0 and not math, 'unclosed brace or math delimiter')
    stack = []
    for match in re.finditer(r'\\(begin|end)\{([^}]+)\}|(?<!\\)&', src):
        action, name = match.groups()
        if action == 'begin':
            stack.append(name)
        elif action == 'end':
            require(stack and stack.pop() == name, f'environment mismatch at {name}')
        else:
            require('tabular' in stack or 'aligned' in stack, 'misplaced alignment tab')
    require(not stack, 'unclosed environment')
    for decl, use in [('label','(?:eqref|ref)'), ('bibitem','cite')]:
        keys = re.findall(r'\\'+decl+r'(?:\[[^\]]*\])?\{([^}]+)\}',src)
        cited = re.findall(r'\\'+use+r'(?:\[[^\]]*\])?\{([^}]+)\}',src)
        require(len(set(keys)) == len(keys), 'duplicate '+decl)
        for group in cited:
            require(set(map(str.strip, group.split(','))) <= set(keys), f'undefined {group}')
        if decl == 'bibitem':
            require(set(cited) == set(keys), 'unused reference')
    print('PASS TeX: 0 unbalanced braces, 0 unmatched environments, 0 undefined refs/eqrefs/cites, clean escaping')
    print('PASS paper.tex exactly regenerated from PAPER.md')


def main():
    expected = {f'{s}.json' for s in PACKINGS} | {'phantom_5_4.json','phantom_25_4.json','certs_manifest.json'}
    files = list(DATA.iterdir())
    require({f.name for f in files} == expected, 'unexpected or missing witness file')
    total = sum(f.stat().st_size for f in files)
    require(total < 2_000_000, 'witness budget exceeded')
    for name, spec in PACKINGS.items():
        check_packing(name, *spec)
    for n in (5,25):
        check_phantom(n)
    small_five()
    for n, slopes in [(11,24),(13,48),(17,120)]:
        small_planes(n, slopes)
    manifest()
    lint_tex()
    print(f'100% PASS: 20 geometric witnesses plus manifest ({total:,} bytes), finite checks and manuscript lint.')


if __name__ == '__main__':
    main()
