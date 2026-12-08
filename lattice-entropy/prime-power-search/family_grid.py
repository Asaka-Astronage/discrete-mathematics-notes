# 問い2：族ごとの比の上限の表（8 群 × 4 族 × 比 Rb・Rc・Rcomb・R33・Rbd）。最良の行は経路B（添字の表）で計算し直す。
import sys, json
import numpy as np
from ent import G as Gr, ratios
import fam as F
RN = ["Rb", "Rc", "Rcomb", "R33", "Rbd"]
rows = []; tab = {}
for shape, q in F.groups():
    g = Gr(shape); gn = F.gname(shape)
    for fm in ["pm", "sub", "gauss", "rand"]:
        best = {r: (-1, None) for r in RN}
        for nm, par, a in F.family(g, fm):
            Q = ratios(g, a, q)
            for r in RN:
                den = {"Rb": "sigma", "Rc": "dUU", "Rcomb": "Dq", "R33": "Dq", "Rbd": "dUU"}[r]
                if Q[den] > 1e-4 and Q[r] > best[r][0]: best[r] = (Q[r], (nm, par, a, Q))
        for r in RN:
            v, info = best[r]
            if info is None: continue
            nm, par, a, Q = info
            QB = ratios(g, a, q, "B")
            num = {"Rb": "Dq", "Rc": "lin", "Rcomb": "lin", "R33": "dUU", "Rbd": "Dq"}[r]
            den = {"Rb": "sigma", "Rc": "dUU", "Rcomb": "Dq", "R33": "Dq", "Rbd": "dUU"}[r]
            rows.append({"id": "%s:%s:%s:%s=%g" % (gn, r, fm + "/" + nm, "par", par), "ratio": v, "num": Q[num], "den": Q[den], "q": q, "arm": "cpu",
                         "routeB_ratio": QB[r], "diffAB": abs(QB[r] - v), "dist": a.tolist()})
            tab[(gn, r, fm)] = v
json.dump(rows, open(sys.argv[1], "w"), indent=1)
# 表の印字
for r in RN:
    print("== %s ==" % r)
    print("%-6s %4s %9s %9s %9s %9s" % ("群", "q", "pm", "sub", "gauss", "rand"))
    for shape, q in F.groups():
        gn = F.gname(shape)
        print("%-6s %4d " % (gn, q) + " ".join("%9.4f" % tab.get((gn, r, fm), float("nan")) for fm in ["pm", "sub", "gauss", "rand"]))
print("経路A・B の差の最大: %.2e" % max(r["diffAB"] for r in rows))
