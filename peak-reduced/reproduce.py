"""Strip transfer, Table 12 and the published LC/ULC checks. No dependencies."""
import argparse
import json
from fractions import Fraction
from hashlib import sha256
from math import comb


def transfer_rows(max_n, riordan):
    # Include the constant coefficient at index zero. The zero polynomial has [0].
    rows = [[int(not riordan)]] + [[0] * ((n - 1) // 2 + 2) for n in range(1, max_n + 1)]
    last_bound = [0] * (max_n + 1)
    for cap in range((max_n - 1) // 2 + 1):
        current = [1] + [0] * cap
        for n in range(1, max_n + 1):
            if n > 2 * cap:
                rows[n][cap + 1] = current[0] - last_bound[n]
                last_bound[n] = current[0]
            padded = [0, *current, 0]
            nxt = [padded[i] + padded[i + 1] + padded[i + 2] for i in range(cap + 1)]
            if riordan:
                nxt[0] -= current[0]
            current = nxt
    return rows


def actual_coefficients(row):
    last = len(row) - 1
    while last > 0 and row[last] == 0:
        last -= 1
    return row[:last + 1]


def first_return_rows(max_n):
    """Cumulative versions of (6.2),(6.3), with a first return U A D B."""
    result = [[[int(family == 0)]] + [[0] * ((n-1)//2+2) for n in range(1, max_n+1)]
              for family in (0, 1)]
    if max_n == 0:
        return result
    smaller = [[0] * max_n, [0] * max_n]
    for cap in range((max_n-1)//2+1):
        bounded = [[1] + [0] * (max_n-1) for _ in (0, 1)]
        for length in range(1, max_n):
            for family, counts in enumerate(bounded):
                horizontal = counts[length-1] if family == 0 else 0
                pairs = sum(smaller[0][i] * counts[length-2-i] for i in range(length-1))
                counts[length] = horizontal + pairs
        for family, counts in enumerate(bounded):
            for length in range(2*cap, max_n):
                result[family][length+1][cap+1] = counts[length] - smaller[family][length]
        smaller = bounded
    return result


def scan(rows):
    violations = []
    ulc_first = None
    witness = None
    comparisons = 0
    for n, row in enumerate(rows):
        a = actual_coefficients(row)
        d = len(a) - 1
        for j in range(1, d):
            sq = a[j] ** 2
            neighbors = a[j - 1] * a[j + 1]
            comparisons += 1
            if sq < neighbors:
                violations.append([n, j])
            if ulc_first is None and sq * j * (d - j) < neighbors * (j + 1) * (d - j + 1):
                ulc_first = [n, j]
                normalized = [Fraction(a[i], comb(d, i)) for i in (j-1, j, j+1)]
                if normalized[1]**2 >= normalized[0] * normalized[2]:
                    raise ArithmeticError("normalized rational comparison disagrees")
                witness = {"degree": d, "coefficients": a[j-1:j+2], "ordinary_gap": sq-neighbors,
                           "cleared_ULC_gap": sq*j*(d-j)-neighbors*(j+1)*(d-j+1)}
    return {"inequalities": comparisons, "LC_violations": violations, "first_ULC_failure": ulc_first,
            "ULC_witness": witness}


def digest(rows):
    h = sha256()
    for row in rows:
        for v in actual_coefficients(row):
            data = v.to_bytes((v.bit_length() + 7) // 8, "big")
            h.update(len(data).to_bytes(4, "big"))
            h.update(data)
        h.update(b"\xff\xff\xff\xff")
    return h.hexdigest()


TABLE_12 = (
    [[1], [0, 1], [0, 1], [0, 1, 1], [0, 1, 3], [0, 1, 7, 1], [0, 1, 15, 5],
     [0, 1, 31, 18, 1], [0, 1, 63, 56, 7], [0, 1, 127, 161, 33, 1], [0, 1, 255, 441, 129, 9]],
    [[0], [0, 1], [0], [0, 0, 1], [0, 0, 1], [0, 0, 2, 1], [0, 0, 3, 3],
     [0, 0, 5, 9, 1], [0, 0, 8, 23, 5], [0, 0, 13, 57, 20, 1], [0, 0, 21, 136, 68, 7]],
)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max-n", type=int, default=200)
    args = p.parse_args()
    if args.max_n < 0:
        p.error("--max-n must be nonnegative")
    result = {"n_min": 0, "n_max": args.max_n}
    recurrence = first_return_rows(args.max_n)
    for riordan, name, table in zip((False, True), ("Motzkin", "Riordan"), TABLE_12):
        rows = transfer_rows(args.max_n, riordan)
        if rows != recurrence[int(riordan)]:
            raise ArithmeticError(f"First-return and strip methods differ: {name}")
        for n, (row, expected) in enumerate(zip(rows, table)):
            if actual_coefficients(row) != expected:
                raise ArithmeticError(f"Table 12 mismatch at {name}, n={n}")
        result[name] = scan(rows)
        result[name]["sha256_coefficients"] = digest(rows)
    print(json.dumps(result, indent=2))
    return int(any(result[name]["LC_violations"] for name in ("Motzkin", "Riordan")))


if __name__ == "__main__":
    raise SystemExit(main())
