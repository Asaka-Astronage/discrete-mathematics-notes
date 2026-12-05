# 一般の三つ組で「m^rob ≤ C(J1+J2+J3)」が偽になる3値の例。
# 群 {A,B} の印 C を一様に近く取り、Q=C、Z=C の写し（Z は Q の全単射）。P は通常 C だが、確率 2ε で記号 '*' になり C を隠す。
# P の値は3つなので P の関数 f は5通り（全分割）＝ inf は厳密に（浮動小数で）出る。
import math, numpy as np; from pair_laws import ent, set_partitions
def cmi(W, a, b, c):
    def Hm(axes):
        drop = tuple(i for i in range(3) if i not in axes); return ent(W.sum(drop) if drop else W)
    return Hm((a, c)) + Hm((b, c)) - Hm((a, b, c)) - Hm((c,))
for eps in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-8):
    al = (1 - 2 * eps) / 2
    W = np.zeros((3, 2, 2))          # P∈{A,*,B}, Q∈{A,B}, Z∈{A,B}
    W[0, 0, 0] = al; W[2, 1, 1] = al; W[1, 0, 0] = eps; W[1, 1, 1] = eps
    J1 = cmi(W, 2, 1, 0); J2 = cmi(W, 2, 0, 1); J3 = cmi(W, 0, 1, 2); T = W.sum(2)
    HQ = ent(T.sum(0)); HP = ent(T.sum(1)); HPQ = ent(T); vals = []
    for l in set_partitions(3):
        lab = np.array(l); C = np.zeros((lab.max() + 1, 2)); np.add.at(C, lab, T); Hf = ent(C.sum(1)); HfQ = ent(C)
        vals.append(((HP - Hf) + (HfQ - Hf) - (HPQ - Hf) + (HfQ - HQ), l))
    m, l = min(vals); J = J1 + J2 + J3
    print(f"ε={eps:.0e}: J1={J1:.3e} J2={J2:.1e} J3={J3:.1e}  m^rob={m:.3e}（最良の分割 {l}）  m/(J1+J2+J3)={m/J:.2f}  m/(J·log(1/ε))={m/(J*math.log(1/eps)):.3f}")
