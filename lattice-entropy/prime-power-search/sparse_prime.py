"""Closed form for the weighted Bernoulli sum and a binomial check of the ordinary sum."""
from math import expm1, fsum, isqrt, log, log1p


def entropy(masses):
    return -fsum(p*log(p) for p in masses if p > 0)


def ratio(q, c):
    if q < 3 or any(q % v == 0 for v in range(2, isqrt(q)+1)):
        raise ValueError("q must be an odd prime")
    p = c/q
    if not 0 < p < 1:
        raise ValueError("c/q must be in (0,1)")
    # Each nonzero residue has the same probability by multiplication by a unit.
    nonzero_mass = (-expm1(q*log1p(-p)) - p**q)*(q-1)/q
    hw = entropy([nonzero_mass, 1-nonzero_mass]) + nonzero_mass*log(q-1)
    # The only wrap for Bin(q,p) is its atom at q, which merges with 0.
    # Start the recurrence at the mode to avoid underflow at an endpoint.
    mode = int((q+1)*p)
    mode = min(mode, q)
    pmf = [0.]*(q+1)
    pmf[mode] = 1.
    for k in range(mode, q):
        pmf[k+1] = pmf[k]*(q-k)/(k+1)*p/(1-p)
    for k in range(mode, 0, -1):
        pmf[k-1] = pmf[k]*k/(q-k+1)*(1-p)/p
    total = fsum(pmf)
    pmf[0] += pmf.pop()
    hs = entropy(x/total for x in pmf)
    hu = entropy([p, 1-p])
    return (hw-hu)/(hs-hu)


if __name__ == "__main__":
    import gzip
    import json
    from pathlib import Path
    from math import isclose
    with gzip.open(Path(__file__).with_name("endgame.json.gz"), "rt") as stream:
        rows = json.load(stream)
    for r in rows:
        if "pm_eps=c/q" in r["id"]:
            c = float(r["id"].rsplit("=", 1)[1])
            measured = ratio(r["q"], c)
            if not isclose(measured, r["ratio"], abs_tol=2e-8):
                raise ValueError(r["id"])
            print(r["q"], c, f"{measured:.7f}")
