"""Independent certificate by a triangular factorization and two exact minors."""

import argparse
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def linear_combination(coefficients, rows):
    out = {}
    for r, a in coefficients.items():
        for j, b in rows[r].items():
            out[j] = out.get(j, 0) + a*b
    return {j: x for j, x in out.items() if x}


def determinant(rows):
    """Clear row denominators, then use the fraction-free Sylvester identity."""
    scale = 1
    a = []
    for row in rows:
        d = math.lcm(*(Q(x).denominator for x in row))
        a.append([int(d*x) for x in row])
        scale *= d
    if not a:
        return Q(1)
    previous = 1
    sign = 1
    for k in range(len(a)-1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                z = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(z, previous)
                require(rem == 0, "nonintegral Bareiss step")
        previous = a[k][k]
    return Q(sign * a[-1][-1], scale)


def verify(data):
    n = data["size"]
    height = n.bit_length()-1
    require(n >= 2 and 1 << height == n, "size")
    paths = data["t_by_path"]
    require(all(len(path) < height and set(path) <= set("LR") for path in paths), "path")
    rotations = {}
    for index in range(1, n):
        path = bin(index)[3:].translate(str.maketrans("01", "LR"))
        t = Q(paths.get(path, data["default_t"]))
        a, b = t.numerator, t.denominator
        rotations[index] = Q(b*b-a*a, b*b+a*a), Q(2*a*b, b*b+a*a)

    # B_ij is the product of the selected rotation entries on column j's path.
    matrix = [{} for _ in range(n)]
    for j in range(n):
        for i in range(n):
            value = Q(1)
            node = 1
            for level in reversed(range(height)):
                c, s = rotations[node]
                col_bit, row_bit = (j >> level) & 1, (i >> level) & 1
                value *= ((c, s), (-s, c))[row_bit][col_bit]
                if not value:
                    break
                node = 2*node + col_bit
            if value:
                matrix[i][j] = value

    def row_forms(node, size):
        """Rows of F=L^{-1}P as linear forms on the original input rows."""
        if size == 1:
            return [0], [{0: Q(1)}]
        m = size//2
        c, s = rotations[node]
        require(abs(c) != abs(s), "rotation tie")
        if abs(c) > abs(s):
            top, bottom, gain = 0, m, s/c
        else:
            top, bottom, gain = m, 0, c/s
        p, first = row_forms(2*node, m)
        q, second = row_forms(2*node+1, m)
        labels = [top+i for i in p] + [bottom+i for i in q]
        forms = [{top+i: x for i, x in row.items()} for row in first]
        for row in second:
            form = {bottom+i: x for i, x in row.items()}
            if gain:
                form.update({top+i: gain*x for i, x in row.items()})
            forms.append(form)
        return labels, forms

    p, forms = row_forms(1, n)
    require(sorted(p) == list(range(n)), "permutation")
    pos = {r: i for i, r in enumerate(p)}
    upper = [linear_combination(f, matrix) for f in forms]
    # Invert the unit lower triangular F P^T by substitution.
    lower = []
    for i, f in enumerate(forms):
        g = {pos[r]: x for r, x in f.items()}
        require(max(g) == i and g[i] == 1, "unit lower triangular inverse")
        row = linear_combination({j: -x for j, x in g.items() if j < i}, lower)
        require(all(abs(x) < 1 for x in row.values()), "non-strict GEPP multiplier")
        row[i] = Q(1)
        lower.append(row)
        require(i in upper[i] and min(upper[i]) == i, "invalid upper triangular pivot")
        require(linear_combination(row, upper) == matrix[p[i]], "PB != LU")
    u = max(abs(x) for row in upper for x in row.values())

    witness = data["certificate"]
    k, r, j = witness["eliminations"], witness["original_row"]-1, witness["column"]-1
    require(0 <= k < n and r in p[k:] and k <= j < n, "inactive entry")
    cols = list(range(k))
    def minor(rows, columns):
        return determinant([[matrix[i].get(col, 0) for col in columns] for i in rows])
    leading = minor(p[:k], cols)
    bordered = minor(p[:k]+[r], cols+[j])
    value = bordered/leading
    require(u == Q(witness["U_max"]), "incorrect U max")
    require(value == Q(witness["signed_value"]) and abs(value) > u, "incorrect witness")
    return dict(size=n, U_max=str(u), leading_minor=str(leading), bordered_minor=str(bordered),
                signed_entry=str(value), excess=str(abs(value)-u), ratio=str(abs(value)/u))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?",
                        default=Path(__file__).with_name("counterexample.json"))
    try:
        print(json.dumps(verify(json.loads(parser.parse_args().file.read_text())), indent=2))
    except (ValueError, ArithmeticError, KeyError, OSError) as error:
        sys.exit(str(error))
