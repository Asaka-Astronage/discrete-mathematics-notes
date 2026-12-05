"""S_Z★ の検査：½(𝔇⁽¹⁾+𝔇⁽²⁾) − [½(R_1+R_2) + (d11⁻+d22⁻−2k)] を J1 と比べる。浮動小数。
𝔇⁽²⁾ = E_s d[(U|s);(−V|s)]（measure(p1,p2) の Dfib）、𝔇⁽¹⁾ は役の入れ替え（measure(p2,p1) の Dfib）。"""
import numpy as np, json, math
from measure import *
def unif(N): return np.arange(N), np.full(N, 1.0 / N)
cases = [("gauss 3 / 3.3", gauss(3, 20), gauss(3.3, 22)), ("gauss 3 / 3.1", gauss(3, 20), gauss(3.1, 21)), ("gauss 2 / 4", gauss(2, 14), gauss(4, 26)), ("gauss 1 / 4", gauss(1, 8), gauss(4, 26)),
         ("gauss 3 / tilt(3,0.5)", gauss(3, 20), gauss(3, 20, tilt=.5)), ("gauss 3 / uniform 8", gauss(3, 20), unif(8)), ("gauss 2 / dust(3,0.05)", gauss(2, 14), mixdust(3, 18, .05)),
         ("uniform 8 / uniform 12", unif(8), unif(12)), ("bern .1 / bern .3", (np.array([0, 1]), np.array([.9, .1])), (np.array([0, 1]), np.array([.7, .3]))),
         ("tilt(2,.5) / tilt(2,.5)", gauss(2, 14, tilt=.5), gauss(2, 14, tilt=.5)), ("uniform 8 / sidon6", unif(8), (np.array([0, 1, 3, 7, 12, 20]), np.full(6, 1 / 6)))]
out = []
for name, p1, p2 in cases:
    r = measure(p1, p2); r2 = measure(p2, p1)
    R2 = r['R2']; R1 = r2['R2']; sg = r['d11m'] + r['d22m'] - 2 * r['k']
    Dbar = 0.5 * (r['Dfib'] + r2['Dfib']); rhs0 = 0.5 * (R1 + R2) + sg; J1 = r['I_UV_S']
    one = r['Dfib'] - (R2 + sg); two = r2['Dfib'] - (R1 + sg)
    print(f"{name:26s} k={r['k']:.5f} J1={J1:.2e} 𝔇2={r['Dfib']:.5f} 𝔇1={r2['Dfib']:.5f} R1={R1:.5f} R2={R2:.5f} Rbar={(R1+R2)/2:.5f} sg={sg:+.5f} | 片側の差/J1: {one/J1:+.3f}, {two/J1:+.3f} | 平均の差/J1={(Dbar-rhs0)/J1:+.3f} | 片側の差/√(J1/2)={max(one,two)/math.sqrt(J1/2):+.3f}")
    out.append(dict(id=name, k=r['k'], J1=J1, D2=r['Dfib'], D1=r2['Dfib'], R1=R1, R2=R2, sg=sg, avg_gap_over_J1=(Dbar - rhs0) / J1, one_sided=[one, two]))
