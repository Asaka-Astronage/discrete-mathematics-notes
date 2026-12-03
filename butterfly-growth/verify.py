"""Exact direct GEPP. Exit 0 only for strict pivots and a transient excess."""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_tree(data):
    size = data["size"]
    check(isinstance(size, int) and size >= 2 and size & (size-1) == 0,
          "invalid size")
    height = size.bit_length()-1
    default = Fraction(data["default_t"])
    angles = {p: Fraction(t) for p, t in data["t_by_path"].items()}
    check(all(len(p) < height and set(p) <= {"L", "R"} for p in angles),
          "invalid tree path")

    def block(path):
        if len(path) == height:
            return [[Fraction(1)]]
        t = angles.get(path, default)
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        check(c*c+s*s == 1, "rotation")
        left, right = block(path+"L"), block(path+"R")
        top = [[c*x for x in a] + [s*x for x in b] for a, b in zip(left, right)]
        bottom = [[-s*x for x in a] + [c*x for x in b] for a, b in zip(left, right)]
        return top + bottom

    return block("")


def eliminate(matrix, witness_steps):
    n = len(matrix)
    labels = list(range(1, n+1))
    pivots = []
    margins = []
    stages = [max(abs(x) for row in matrix for x in row)]
    frozen = Fraction(0)
    witness = None
    for k in range(n):
        if k == witness_steps:
            value, i, j = max((abs(matrix[i][j]), -i, -j) for i in range(k, n)
                              for j in range(k, n))
            i, j = -i, -j
            witness = dict(eliminations=k, current_row=i+1, original_row=labels[i],
                           column=j+1, signed_value=str(matrix[i][j]), abs_value=str(value))
        pivot = max(range(k, n), key=lambda i: abs(matrix[i][k]))
        magnitude = abs(matrix[pivot][k])
        check(magnitude > 0, f"zero pivot in column {k+1}")
        if k < n-1:
            second = max(abs(matrix[i][k]) for i in range(k, n) if i != pivot)
            check(magnitude > second, f"tied pivot in column {k+1}")
            margins.append(magnitude-second)
        pivots.append(pivot+1)
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        labels[k], labels[pivot] = labels[pivot], labels[k]
        pivot_row = matrix[k]
        frozen = max(frozen, max(map(abs, pivot_row)))
        if k == n-1:
            break
        nonzero_cols = [j for j in range(k+1, n) if pivot_row[j]]
        active = Fraction(0)
        for i in range(k+1, n):
            row = matrix[i]
            if row[k]:
                multiplier = row[k] / pivot_row[k]
                row[k] = Fraction(0)
                for j in nonzero_cols:
                    row[j] -= multiplier * pivot_row[j]
            active = max(active, max(map(abs, row[k+1:])))
        stages.append(max(frozen, active))
    u = max(abs(x) for row in matrix for x in row)
    check(max(stages) > u, "no strict counterexample")
    return dict(initial_max=stages[0], peak=max(stages), U_max=u, min_pivot_gap=min(margins),
                peak_after=[i for i, v in enumerate(stages) if v == max(stages)],
                U_first_max_1based=next((i+1, j+1) for i in range(n) for j in range(i,n)
                                        if abs(matrix[i][j]) == u),
                witness=witness, pivots=pivots, permutation=labels, stages=stages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?",
                        default=Path(__file__).with_name("counterexample.json"))
    parser.add_argument("--trace", action="store_true", help="emit all stages, pivots and U")
    args = parser.parse_args()
    data = json.loads(args.file.read_text())
    matrix = read_tree(data)
    expected = data.get("certificate", {})
    result = eliminate(matrix, expected.get("eliminations", 28))
    if expected:
        w = result["witness"]
        for key in ("original_row", "column", "signed_value"):
            check(w[key] == expected[key], f"incorrect {key}")
        check(abs(Fraction(w["signed_value"])) > result["U_max"], "witness does not exceed U")
        check(result["U_max"] == Fraction(expected["U_max"]), "incorrect U norm")
    if args.trace:
        result["U"] = matrix
    else:
        for key in ("stages", "pivots", "permutation"):
            del result[key]
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ArithmeticError, KeyError, OSError) as error:
        sys.exit(str(error))
