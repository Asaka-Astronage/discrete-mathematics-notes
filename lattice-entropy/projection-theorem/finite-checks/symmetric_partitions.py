# 比が 0.47 を越えた点（±1(t1), ±2(t2)）で inf の上界をさらに詰める。
# (i) |P| の軌道（{0},{±1},…,{±8}）の全分割 Bell(9)=21147 通り、(ii) その上位 40 から1点移動の局所探索、(iii) 乱数出発 30 本。
import numpy as np; from pair_laws import *
from partition_search import local
rng = np.random.default_rng(11)
def tight(t1, t2):
    p = norm({0: 1-2*t1-2*t2, 1: t1, -1: t1, 2: t2, -2: t2}); q = Js(p); k = q['k']; pq = PQtab(q['b']); Ps = pq.Ps
    orb = np.abs(Ps); no = orb.max() + 1
    vals = []
    for l in set_partitions(no):
        lab = np.array(l)[orb]; vals.append((pq.F(lab), tuple(l)))
    vals.sort(); best = vals[0][0]; src = 'orbit-full'
    for v, l in vals[:40]:
        w, _ = local(pq, np.array(l)[orb])
        if w < best: best = w; src = 'orbit+local'
    for i in range(30):
        w, _ = local(pq, rng.integers(0, 2 + i % 6, len(Ps)))
        if w < best: best = w; src = 'random+local'
    J3 = q['J1'] + q['J2'] + q['J3']
    print(f"t1={t1} t2={t2}: ΣJ/k={q['SJ']/k:.4f} 軌道全分割の最小 m/ΣJ={vals[0][0]/q['SJ']:.3f}（分割 {vals[0][1]}） 最良 m/ΣJ={best/q['SJ']:.3f} m/(J1+J2+J3)={best/J3:.3f} [{src}]", flush=True)
if __name__ == '__main__':
    for t1, t2 in ((1e-2, 3e-4), (1e-2, 1e-4), (1.2e-2, 3e-4), (1.3e-2, 2e-4), (1e-3, 1e-5), (1e-4, 1e-7)):
        tight(t1, t2)
