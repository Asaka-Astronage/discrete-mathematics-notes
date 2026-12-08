"""Check archived threshold witnesses, multi-sum ratios and conditional statistics."""
import gzip
import json
import math
import re
import sys
from functools import cache
from pathlib import Path

import numpy as np

from coefficients import coeffs, eta_star, lam_bound, lam_tree
from conditional import LAM, endgame
from ent import G, ratios

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "odd-order-search"))
from fp import Grp, parts


def read(name):
    with gzip.open(HERE / name, "rt") as stream:
        return json.load(stream)


def close(a, b, tol=1e-8):
    if not math.isclose(a, b, abs_tol=tol, rel_tol=tol):
        raise ValueError((a, b))


def shape_of(name):
    if name.startswith("F"):
        p, n = map(int, name[1:].split("^"))
        return (p,) * n
    return tuple(map(int, re.findall(r"\d+", name)))


def check_thresholds():
    data = read("thresholds.json.gz")
    group = cache(Grp)
    laws = [np.asarray(x) for x in data["laws"]]
    for x in laws:
        close(x.sum(), 1)
        if x.min() < 0:
            raise ValueError("negative mass")
    checked = 0
    for r in data["rows"]:
        if not {"k", "D", "A", "eta_thr"} <= r.keys():
            continue
        close(r["k"], (r["A"] - r["D"])*r["eta_thr"])
        if "laws" in r:
            shape = shape_of(r["id"].split(":")[0])
            k, d, cost = parts(group(shape), *(laws[i] for i in r["laws"]))
            for a, b in [(k, r["k"]), (d, r["D"]), (min(cost), r["A"])]:
                close(a, b)
            checked += 1
    totals = [r for r in data["rows"] if r["id"].endswith(":totals")]
    print(checked, "witness quadruples and", sum(r["n_opt"] for r in totals), "reported local fits")


def check_endgame():
    rows = read("endgame.json.gz")
    checked = conditional = constants = 0
    for r in rows:
        identifier = r["id"]
        group, kind, *_ = identifier.split(":")
        q = r["q"]
        if kind == "eta_star":
            cost = lam_tree(q)[0] if identifier.endswith("tree") else lam_bound(q)
            close(cost, r["Lambda"])
            a, b = coeffs(q, cost)
            close(a, r["A_q"])
            close(b, r["B_q"])
            close(1/eta_star(q, cost)+1, r["Cd"])
            constants += 1
        elif "Xs" in r:
            eta = float(identifier.split("eta=")[1].split(":")[0])
            out = endgame(G(shape_of(group)), q, list(map(np.array, r["Xs"])), np.array(r["X0"]), eta, LAM[q])
            close(out["k"], r["k"])
            for name, value in r["ratios_ctx"].items():
                # Ratios of tiny differences of entropies can lose significant digits.
                if (value is None) != (out["ratios"][name] is None):
                    raise ValueError((identifier, name, "undefined ratio"))
                if value is not None:
                    close(out["ratios"][name], value, tol=3e-4)
            conditional += 1
        elif r.get("dist") is not None or "pm_eps=c/q" in identifier:
            law = r.get("dist")
            if law is None:
                e = float(identifier.rsplit("=", 1)[1])/q
                law = [1-e,e]+[0]*(q-2)
            shape = shape_of(group)
            # Direct convolution for small groups and for tiny rare-event probabilities.
            route = "B" if math.prod(shape) <= 125 else "A"
            out = ratios(G(shape), np.asarray(law), q, route)
            key = {"ctx":"Rcomb", "sparse_limit":"Rc"}.get(kind, kind)
            close(out[key], r["ratio"], tol=3e-6)
            for key in ("Rb", "Rc", "Rcomb", "R33", "Rbd"):
                if key in r:
                    close(out[key], r[key], tol=3e-6)
            checked += 1
    print(checked, "single-law rows,", conditional, "conditional arrays,", constants, "root calculations")


if __name__ == "__main__":
    check_thresholds()
    check_endgame()
