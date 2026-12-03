"""Choose the same test heights on small, diffusive, and near-maximal scales."""
import argparse
import json
from math import isqrt
import subprocess

from reproduce import transfer_rows


def centers(n):
    length = n-1
    root = isqrt(length)
    three_quarters = isqrt(isqrt(length**3))
    points = {0, 1, 2, 3, 4, 8, 16, 32, 64,
              root//4, root//2, root, 2*root, 4*root,
              three_quarters//2, three_quarters, 2*three_quarters,
              length//8, length//4, length//3, length//2-2}
    return sorted({h+j for h in points for j in (-1, 0, 1) if 0 <= h+j < length//2})


def compare_triples(executable, max_n):
    """Compare every reported triple to independent strip-transfer coefficients."""
    rows = {d: transfer_rows(max_n, d == 1) for d in (2, 1)}
    comparisons = 0
    for n in range(3, max_n+1):
        heights = range((n-1)//2)
        command = [executable, str(n), "--triples", *map(str, heights)]
        output = subprocess.check_output(command, text=True).splitlines()
        if len(output) != 2*len(heights):
            raise ArithmeticError(f"wrong number of triples at n={n}")
        for line, (d, h) in zip(output, ((d, h) for d in (2, 1) for h in heights)):
            if list(map(int, line.split())) != [d, h, *rows[d][n][h:h+3]]:
                raise ArithmeticError(f"wrong sparse triple at {(n,d,h)}")
            comparisons += 1
    return {"first_n": 3, "last_n": max_n, "triples_compared": comparisons, "differences": 0}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("executable")
    p.add_argument("n", type=int, nargs="*")
    p.add_argument("--verify-through", type=int, help="check every sparse triple against strip transfer")
    args = p.parse_args()
    if args.verify_through is not None:
        if args.verify_through < 3:
            p.error("--verify-through must be at least 3")
        print(json.dumps(compare_triples(args.executable, args.verify_through)), flush=True)
    elif not args.n:
        p.error("supply an n or --verify-through")
    for n in args.n:
        subprocess.run([args.executable, str(n), *map(str, centers(n))], check=True)
