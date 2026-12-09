"""Check cyclic differences, expand every block, and reproduce the finite table."""

import csv
import json
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
FIELDS = ["id", "g", "s", "points", "blocks", "max_multiplicity", "size_distribution"]


def check(record):
    g, s, rows = record["g"], record["s"], record["rows"]
    assert type(g) is int and type(s) is int and min(g, s) >= 2
    n = g * s
    differences = Counter()
    row_sizes = Counter()
    blocks = [tuple(a * g + v for v in range(g)) for a in range(s)]
    for row in rows:
        assert len(row) == s
        support = [a for a, v in enumerate(row) if v is not None]
        assert len(support) >= 2
        assert all(type(row[a]) is int and 0 <= row[a] < g for a in support)
        row_sizes[len(support)] += 1
        for a, b in combinations(support, 2):
            differences[a, b, (row[b] - row[a]) % g] += 1
        for c in range(g):
            blocks.append(tuple(a * g + (row[a] + c) % g for a in support))
    assert len(differences) == comb(s, 2) * g and set(differences.values()) == {1}
    assert all(2 <= len(block) < n for block in blocks)
    pairs = Counter(pair for block in blocks for pair in combinations(block, 2))
    assert len(pairs) == comb(n, 2) and set(pairs.values()) == {1}
    sizes = Counter(map(len, blocks))
    predicted = Counter({t: g * count for t, count in row_sizes.items()})
    predicted[g] += s
    assert sizes == predicted
    return dict(
        zip(
            FIELDS,
            [
                record.get("id", "supplied"),
                g,
                s,
                n,
                len(blocks),
                max(sizes.values()),
                " ".join(f"{t}:{sizes[t]}" for t in sorted(sizes)),
            ],
        )
    )


def main():
    if len(sys.argv) > 1:
        for name in sys.argv[1:]:
            print(name, check(json.loads(Path(name).read_text())))
        return
    records = json.loads((HERE / "witnesses.json").read_text())
    assert len(records) == len({item["id"] for item in records}) == 22
    observed = [check(record) for record in records]
    with (HERE / "counts.csv").open(newline="") as f:
        expected = list(csv.DictReader(f))
    assert expected == [{k: str(v) for k, v in row.items()} for row in observed]
    print(f"{len(observed)} certificates and all block-size distributions verified.")


if __name__ == "__main__":
    main()
