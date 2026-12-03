"""A tree family concentrating a trailing block along a chosen elimination path."""

import argparse
import itertools
import json
from fractions import Fraction
from reproduce import gepp, np
from search import construct


def family(lefts, rights, root, turn, amplifier, core_a, core_d, mixer):
    size = 2**(1 + lefts + rights + 2)
    parameters = [Fraction(0)] * (size-1)
    parameters[0] = Fraction(root)
    a, d = 1, 2
    for _ in range(lefts):
        parameters[a] = Fraction(turn)
        a, d = 2*a+1, 2*d+1
    for _ in range(rights):
        parameters[a] = Fraction(turn)
        parameters[d] = Fraction(amplifier)
        a, d = 2*a+2, 2*d+1
    parameters[a] = Fraction(core_a)
    parameters[d] = Fraction(core_d)
    parameters[2*d+2] = Fraction(mixer)
    return parameters


def measure(parameters):
    c = np.array([[float((1-t*t)/(1+t*t)) for t in parameters]])
    s = np.array([[float(2*t/(1+t*t)) for t in parameters]])
    matrix = construct(c, s)[0]
    peak, step, _ = gepp(matrix)
    u = float(np.abs(matrix).max())
    return dict(size=len(matrix), peak=peak, U_max=u, eliminations=step, ratio=peak/u)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default="12/29")
    parser.add_argument("--turn", default="12/29")
    parser.add_argument("--amplifier", default="-1/2")
    parser.add_argument("--core-a", default="3/4")
    parser.add_argument("--core-d", default="1/8")
    parser.add_argument("--mixer", default="2/5")
    options = vars(parser.parse_args())
    for lefts, rights in itertools.product(range(3), range(1, 5)):
        t = family(lefts, rights, **options)
        print(json.dumps(dict(lefts=lefts, rights=rights, **measure(t))))
