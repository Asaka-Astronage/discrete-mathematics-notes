"""Replay the saved prime and composite cyclic witnesses, including all subgroup costs."""
import json
from math import isqrt, log
from pathlib import Path
import numpy as np


def entropy(p):
    p = np.asarray(p)
    positive = p[p>0]
    return -float(positive @ np.log(positive))


def gaussian(order, sigma, center=0):
    x = (np.arange(order)-center+order/2)%order - order/2
    weights = np.exp(-0.5*(x/sigma)**2)
    return weights/weights.sum()


def distance(a,b):
    difference = np.fft.irfft(np.fft.rfft(a)*np.fft.rfft(b).conj(), n=len(a))
    return entropy(difference)-(entropy(a)+entropy(b))/2


def subgroup_cost(law,h):
    # h is subgroup order; contiguous quotient coordinates occur after folding modulo n/h.
    return entropy(law.reshape(h,-1).sum(axis=0)) + (log(h)-entropy(law))/2


def divisors(n):
    small = [x for x in range(1,isqrt(n)+1) if n%x==0]
    return sorted(set(small)|{n//x for x in small})


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("threshold-rows.json").read_text())
    checked = 0
    for row in rows:
        if not row["id"].startswith("Z/") or not row["id"].endswith((":NM",":NM_allsubgroups")):
            continue
        n = row.get("p",row.get("m"))
        par = row["params"]
        if "w" in par:
            nu = np.zeros(n)
            nu[:par["w"]] = 1/par["w"]
            x = gaussian(n,par["sigma"],(par["w"]-1)/2)
            u,v,a,b = nu,nu,x,x
        else:
            u,v,a,b = (gaussian(n,par[key]) for key in ("a1","a2","s1","s2"))
        k = distance(a,b)
        D = distance(u,a)+distance(v,b)
        A = min(subgroup_cost(u,h)+subgroup_cost(v,h) for h in divisors(n))
        for measured, key in ((k,"k"),(D,"D"),(A,"A_min")):
            assert abs(measured-row[key]) < 1e-9, (row["id"],key)
        assert abs(row["eta_eval"]*(A-D)-k-row["margin"])<1e-9
        checked += 1
    print(f"Checked {checked} cyclic witnesses")
