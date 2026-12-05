import numpy as np, math, json, sys, os
from multiprocessing import Pool
from four_inputs import quant, dgauss, herm, normalize
def direction(name, x, g, sigma):
    if name == 'none': return np.zeros(len(x))
    if name == 'cos3': u = np.cos(2 * np.pi * x / 3)
    elif name == 'tilt': u = (-1.0) ** (x % 2)
    elif name[0] == 'h': u = herm(int(name[1:]), x / sigma)
    else: raise KeyError(name)
    return normalize(u, g)
T = (0.05, 0.1, 0.2, 0.4, 0.8)   # ε‖u‖∞
KEYS = ('k', 'J1', 'J2', 'J3', 'J1p', 'J2p', 'J3p', 'SigmaJ', 'm_pi', 'iota', 'dKB_XX', 'e2_slack', 'x_pi', 'y_pi')
def run(cfg):
    s1, s2, c, R, d1, d2 = cfg['sigma'], cfg['sigma2'], cfg['center'], cfg['R'], cfg['d1'], cfg['d2']
    x1, g1 = dgauss(s1, R, c); x2, g2 = dgauss(s2, R, c)
    u1 = direction(d1, x1, g1, s1); u2 = direction(d2, x2, g2, s2)
    sup = max(np.abs(u1).max(), np.abs(u2).max())
    f0 = quant(x1, g1, x2, g2)
    base = "%s+%s:sigma=%g:sigma2=%g:center=%g:R=%d" % (d1, d2, s1, s2, c, R)
    rows = []; sym = {}
    def mk(eps, f, extra):
        r = dict(id=base + ":eps=%.6g" % eps, sigma=s1, center=c, R=R, direction1=d1, direction2=d2, u_norm="L2(G)=1", eps=eps, sigma2=s2,
                 m_pi_base=f0['m_pi'], SigmaJ_base=f0['SigmaJ'], iota_base=f0['iota'], e2_slack_base=f0['e2_slack'], sup_u=float(sup))
        for kk in KEYS: r[kk] = f[kk]
        r.update(extra); return r
    rows.append(mk(0.0, f0, dict(odd_part=0.0)))
    if sup > 0:
        for t in T:
            eps = t / sup
            fp = quant(x1, g1 * (1 + eps * u1), x2, g2 * (1 + eps * u2)); fm = quant(x1, g1 * (1 - eps * u1), x2, g2 * (1 - eps * u2))
            sym[t] = {kk: (fp[kk] + fm[kk]) / 2 - f0[kk] for kk in KEYS}
            odd = (fp['SigmaJ'] - fm['SigmaJ']) / 2
            flip = (fp['e2_slack'] > 0) != (f0['e2_slack'] > 0)
            flipm = (fm['e2_slack'] > 0) != (f0['e2_slack'] > 0)
            rows.append(mk(eps, fp, dict(odd_part=odd, odd_iota=(fp['iota'] - fm['iota']) / 2, sym_SigmaJ=sym[t]['SigmaJ'], sym_m=sym[t]['m_pi'], sym_iota=sym[t]['iota'], e2_flip=bool(flip))))
            rows.append(mk(-eps, fm, dict(odd_part=-odd, odd_iota=-(fp['iota'] - fm['iota']) / 2, sym_SigmaJ=sym[t]['SigmaJ'], sym_m=sym[t]['m_pi'], sym_iota=sym[t]['iota'], e2_flip=bool(flipm))))
        es = np.array([t / sup for t in T[:3]])
        fit = {}
        for kk in ('SigmaJ', 'm_pi', 'iota', 'J3', 'dKB_XX', 'k'):
            y = np.array([sym[t][kk] for t in T[:3]])
            A = np.stack([es ** 2, es ** 4], 1); wgt = 1 / es ** 2   # 相対重み（y ~ ε² を想定）
            co, *_ = np.linalg.lstsq(A * wgt[:, None], y * wgt, rcond=None)
            res = float(np.abs(A @ co - y).max() / (np.abs(y).max() + 1e-300))
            fit[kk] = (float(co[0]), float(co[1]), res)
        for r in rows:
            r['c2_SigmaJ'], r['c4_SigmaJ'] = fit['SigmaJ'][:2]; r['c2_m'], r['c4_m'] = fit['m_pi'][:2]
            r['c2_iota'], r['c4_iota'] = fit['iota'][:2]; r['c2_J3'] = fit['J3'][0]; r['c2_dKB'] = fit['dKB_XX'][0]; r['c2_k'] = fit['k'][0]
            r['fit_res_SigmaJ'] = fit['SigmaJ'][2]; r['fit_res_m'] = fit['m_pi'][2]; r['fit_res_iota'] = fit['iota'][2]
    else:
        for r in rows:
            for kk in ('c2_SigmaJ', 'c4_SigmaJ', 'c2_m', 'c4_m'): r[kk] = None
    return rows
def cfgs():
    L = []
    def add(s1, s2, d1, d2, Rs, c=0.0):
        for R in Rs: L.append(dict(sigma=s1, sigma2=s2, center=c, R=R, d1=d1, d2=d2))
    for d in ('tilt',): add(2, 2, d, d, (8, 10))
    for d in ('tilt', 'cos3', 'h3', 'h4', 'h6'): add(3, 3, d, d, (11, 14))
    for d1, d2 in (('h4', 'h3'), ('cos3', 'tilt'), ('h4', 'none'), ('cos3', 'none'), ('tilt', 'none'), ('h3', 'h5')): add(3, 3, d1, d2, (11, 14))
    for d in ('none', 'h4', 'h3', 'cos3', 'tilt'): add(3, 4, d, d, (13, 16))
    for d in ('none', 'h4', 'h3'): add(3, 3.3, d, d, (12, 15))
    add(3, 3, 'cos3', 'cos3', (11, 14), c=0.5)
    for d in ('tilt', 'cos3', 'h3', 'h4'): add(6, 6, d, d, (19, 22))
    for d1, d2 in (('h4', 'h3'), ('cos3', 'tilt')): add(6, 6, d1, d2, (19, 22))
    for d in ('none', 'h4', 'cos3'): add(6, 6.6, d, d, (19, 22))
    add(5.5, 5.5, 'cos3', 'cos3', (19, 22)); add(5.5, 5.5, 'h4', 'h4', (19, 22))
    return L
if __name__ == "__main__":
    mode = sys.argv[1]
    L = [c for c in cfgs() if (c['sigma'] >= 5) == (mode == 'heavy')]; L.sort(key=lambda c: -c['R'])
    with Pool(int(sys.argv[2])) as pool:
        res = pool.map(run, L, chunksize=1)
    rows = [r for rr in res for r in rr]
    json.dump(dict(rows=rows), open("numbers_main_%s.json" % mode, "w"), indent=1)
    print("rows", len(rows))
