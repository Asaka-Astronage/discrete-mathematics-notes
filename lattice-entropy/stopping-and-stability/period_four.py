import numpy as np, json
from four_inputs import quant, dgauss
out = []
for sig, R in ((3, 14), (3, 11), (6, 22), (2, 10)):
    x, g = dgauss(sig, R); f0 = quant(x, g, x, g)
    for name, u in (("cos(pi x/2)", np.cos(np.pi * x / 2)), ("sin(pi x/2)", np.sin(np.pi * x / 2))):
        for e in (0.2, 0.4, 0.8):
            fp = quant(x, g * (1 + e * u), x, g * (1 + e * u)); fm = quant(x, g * (1 - e * u), x, g * (1 - e * u))
            d = {kk: (fp[kk] + fm[kk]) / 2 - f0[kk] for kk in fp}
            print("sigma=%g R=%d %s eps=%.1f | dk=%.3e (dk/e2=%.4f) | dSJ=%.3e (dSJ/e4=%.5f, /e8=%.4f) base SJ=%.1e | dm=%.3e (/e4=%.5f, /e8=%.4f) | d iota=%+.3e | d dKB_XX=%.3e (/e2=%.4f, /e4=%.4f) | SJ/k^4=%.3f" % (
                sig, R, name, e, d['k'], d['k'] / e**2, d['SigmaJ'], d['SigmaJ'] / e**4, d['SigmaJ'] / e**8, f0['SigmaJ'], d['m_pi'], d['m_pi'] / e**4, d['m_pi'] / e**8, d['iota'], d['dKB_XX'], d['dKB_XX'] / e**2, d['dKB_XX'] / e**4, d['SigmaJ'] / max(d['k'], 1e-300)**4))
            for s, f in ((1, fp), (-1, fm)):
                row = dict(id="%s+%s:sigma=%g:sigma2=%g:center=0:R=%d:eps=%.6g" % (name, name, sig, sig, R, s * e), sigma=sig, sigma2=sig, center=0.0, R=R, direction1=name, direction2=name, u_norm="raw",
                           eps=s * e, m_pi_base=f0['m_pi'], SigmaJ_base=f0['SigmaJ'], odd_part=s * (fp['SigmaJ'] - fm['SigmaJ']) / 2, c2_SigmaJ=None, c4_SigmaJ=None, c2_m=None, c4_m=None, sym_SigmaJ=d['SigmaJ'], sym_m=d['m_pi'], sym_k=d['k'], sym_dKB=d['dKB_XX'])
                for kk in ('k', 'J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p', 'SigmaJ', 'm_pi', 'iota', 'dKB_XX', 'e2_slack', 'x_pi', 'y_pi'): row[kk] = f[kk]
                out.append(row)
json.dump(dict(rows=out), open("numbers_cos4.json", "w"), indent=1)
