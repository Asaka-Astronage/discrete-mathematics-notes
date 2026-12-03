"""Reproduce Table 12 and Conjecture 6.8's numerical checks by strip walks."""

from math import comb


TABLE = {
    "M": [(1,), (0, 1), (0, 1), (0, 1, 1), (0, 1, 3),
          (0, 1, 7, 1), (0, 1, 15, 5), (0, 1, 31, 18, 1),
          (0, 1, 63, 56, 7), (0, 1, 127, 161, 33, 1),
          (0, 1, 255, 441, 129, 9)],
    "R": [(0,), (0, 1), (0,), (0, 0, 1), (0, 0, 1),
          (0, 0, 2, 1), (0, 0, 3, 3), (0, 0, 5, 9, 1),
          (0, 0, 8, 23, 5), (0, 0, 13, 57, 20, 1),
          (0, 0, 21, 136, 68, 7)],
}

def graph_table(maximum):
    """Direct area-sequence enumeration, Definitions 3.3 and 6.1 of the paper."""
    rows = {"M": [(1,)], "R": [(0,)]}
    sequences = [(0,)]
    for n in range(1, maximum + 1):
        counts = {family: [0] * (n + 1) for family in rows}
        for seq in sequences:
            neighbors = [set() for _ in seq]
            for right, width in enumerate(seq):
                for left in range(right - width, right):
                    neighbors[left].add(right)
                    neighbors[right].add(left)
            twins = any(i + 1 in neighbors[i] and
                        neighbors[i] - {i + 1} == neighbors[i + 1] - {i}
                        for i in range(n - 1))
            if twins:
                continue
            nesting = [int(not adj) for adj in neighbors]  # isolated peak-cliques
            for left, adj in enumerate(neighbors):
                for right in adj:
                    if right > left and right + 1 not in adj and left - 1 not in neighbors[right]:
                        for vertex in range(left, right + 1):
                            nesting[vertex] += 1
            degree = max(nesting)
            counts["M"][degree] += 1
            if all(seq[1:]):
                counts["R"][degree] += 1
        for family, row in counts.items():
            while len(row) > 1 and not row[-1]:
                row.pop()
            rows[family].append(tuple(row))
        if n < maximum:
            sequences = [seq + (a,) for seq in sequences for a in range(seq[-1] + 2)]
    return rows


def matrix_rows(family, maximum):
    """Coefficients indexed by polynomial degree, including the constant."""
    rows = [[int(family == "M")]] + [[0] for _ in range(maximum)]
    previous_bound = [0] * maximum
    for h in range((maximum - 1) // 2 + 1):
        v = [1] + [0] * h
        for length in range(maximum):
            if 2 * h <= length:
                rows[length + 1].append(v[0] - previous_bound[length])
            previous_bound[length] = v[0]
            left, right = [0] + v[:-1], v[1:] + [0]
            new = [a + b + c for a, b, c in zip(left, v, right)]
            if family == "R":
                new[0] -= v[0]
            v = new
    for row in rows:
        while len(row) > 1 and row[-1] == 0:
            row.pop()
    return rows


def first_return_rows(maximum):
    """Equations (6.2)-(6.3) evaluated cumulatively at each height cap."""
    rows = {f: [[int(f == "M")]] + [[0] for _ in range(maximum)]
            for f in ("M", "R")}
    previous = {f: [0] * maximum for f in rows}
    for h in range((maximum - 1) // 2 + 1):
        bounded = {f: [1] for f in rows}
        for length in range(1, maximum):
            interior = previous["M"][:length - 1]
            for family, counts in bounded.items():
                after = reversed(counts[:length - 1])
                total = sum(a * b for a, b in zip(interior, after))
                counts.append(total + (counts[-1] if family == "M" else 0))
        for family, counts in bounded.items():
            for length in range(2 * h, maximum):
                rows[family][length + 1].append(
                    counts[length] - previous[family][length])
        previous = bounded
    if maximum >= 2:
        rows["R"][2] = [0]  # the zero polynomial
    return rows


def main():
    assert graph_table(10) == TABLE
    print("Table 12: direct reduced-graph enumeration OK, n=0..10")
    independent = first_return_rows(200)
    for family, reported_ulc in (("M", 89), ("R", 95)):
        rows = matrix_rows(family, 200)
        assert list(map(tuple, rows[:11])) == TABLE[family]
        assert rows == independent[family]
        first_ulc = None
        reported_failures = []
        tests = 0
        for n, row in enumerate(rows):
            d = len(row) - 1
            for j in range(1, d):
                square, product = row[j] ** 2, row[j - 1] * row[j + 1]
                assert square >= product, (family, n, j)
                tests += 1
                if (
                    square * comb(d, j - 1) * comb(d, j + 1)
                    < product * comb(d, j) ** 2
                ):
                    if first_ulc is None:
                        first_ulc = (n, j, d, row[j - 1:j + 2])
                    if n == reported_ulc:
                        reported_failures.append(j)
        print(f"{family}: Table 12 and first-return recurrence OK; "
              f"n=0..200; LC {tests}/{tests}; "
              f"first ULC failure (n,j,d,triple)={first_ulc}; "
              f"ULC failure indices at n={reported_ulc}: {reported_failures}")


if __name__ == "__main__":
    main()
