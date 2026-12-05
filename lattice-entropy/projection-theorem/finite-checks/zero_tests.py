# 「有限台の Z で J2=0 ⟹ a は b の関数（iid なら点質量）」の数値の確認。separated supports（A={0,1,2}, B={0,10,20}）では J2=0 だが J1>0。
from pair_laws import *
for nm, p1, p2 in (('separated supports（一様）', {0: 1/3, 1: 1/3, 2: 1/3}, {0: 1/3, 10: 1/3, 20: 1/3}),
                   ('separated supports（非一様）', {0: .5, 1: .3, 2: .2}, {0: .1, 10: .6, 20: .3}),
                   ('{0,1,2} 一様 iid', {0: 1/3, 1: 1/3, 2: 1/3}, None)):
    q = Js(p1, p2); print(f"{nm}: J1={q['J1']:.3e} J2={q['J2']:.3e} J3={q['J3']:.3e} J1'={q['J1p']:.3e} J2'={q['J2p']:.3e} k={q['k']:.4f}")
