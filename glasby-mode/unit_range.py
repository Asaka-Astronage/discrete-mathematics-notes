"""Consolidate the unit-weight coverage and certify an exponent cutoff for all rows."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys


def exp_lower(integer):
    term = Fraction(1)
    total = term
    for j in range(1, 4*integer+1):
        term *= Fraction(integer, j)
        total += term
    return total


def run(recheck):
    base_files = ["cert-1000.json", "cert-1001-10000.json", "cert-10001-40000.json",
                  "cert-40001-75000.json", "cert-75001-100000.json"]
    high = 1
    for filename in base_files:
        record = json.loads(Path(filename).read_text())
        lo, end = record["m"]
        if lo != high+1 or record["counts"]["unit_rows"] != end-lo+1:
            raise ArithmeticError("initial coverage")
        high = end
    names = ["unit-critical-100001-1000000.json", "unit-critical-1000001-4000000.json",
             "unit-extended.jsonl"]
    for name in names:
        for line in Path(name).read_text().splitlines():
            record = json.loads(line)
            lo, end = record["m"]
            expected = (end-1)//6 - (lo-2)//6
            if (lo != high+1 or lo > end or record["a"] != 1 or record["positive_l"] != "all"
                    or record["counts"]["remaining_rows"] != expected):
                raise ArithmeticError("critical-branch coverage")
            if recheck:
                command = [sys.executable, "-B", "critical_unit.py", "--m-min", str(lo),
                           "--m-max", str(end)]
                if json.loads(subprocess.check_output(command)) != record:
                    raise ArithmeticError(f"recheck failed on {lo}..{end}")
            high = end
    first_s = (high+2)//3+1
    t = 1
    while exp_lower(t) <= 1000*first_s:
        t += 1
    return dict(weight=1, all_positive_powers_through_m=high, first_s=first_s,
                log_upper_integer=t, all_rows_for_powers_through=9*first_s//(2*t))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recheck", action="store_true", help="recompute the critical unit rows")
    print(json.dumps(run(parser.parse_args().recheck)))
