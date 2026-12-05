import json, math
rows = json.load(open("numbers_main_light.json"))['rows'] + json.load(open("numbers_main_heavy.json"))['rows']
by = {}
for r in rows: by.setdefault(r['id'].split(':eps=')[0], []).append(r)
out = []
print("| 配置 (dir1+dir2:σ:σ2:中心:R) | ε | ΣJ(+ε) | ΣJ(−ε) | m(+ε) | ι(+ε) | ι(−ε) | ι_base | ι⁺/ΣJ | ι⁺/ΣJ^1.5 | ι/√(mxy) (+ε) | (ι−ι_base)_sym/ε⁶ | e2_slack(+ε) | 符号変化 |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
summ = {}
for key, rs in by.items():
    base = [r for r in rs if r['eps'] == 0][0]
    pos = sorted([r for r in rs if r['eps'] > 0], key=lambda r: r['eps'])
    neg = {round(-r['eps'], 9): r for r in rs if r['eps'] < 0}
    for rp in pos:
        rm = neg[round(rp['eps'], 9)]
        best = None
        for r in (rp, rm):
            ok = r['SigmaJ'] > 20 * base['SigmaJ'] and r['SigmaJ'] > 1e-9
            r['iota_plus_over_SigmaJ'] = (max(r['iota'], 0) / r['SigmaJ']) if ok else None
            r['iota_plus_over_SigmaJ32'] = (max(r['iota'], 0) / r['SigmaJ'] ** 1.5) if ok else None
            g = r['m_pi'] * r['x_pi'] * r['y_pi']
            okg = ok and min(r['m_pi'], r['x_pi'], r['y_pi']) > 20 * max(base['m_pi'], base['x_pi'], base['y_pi'], 1e-12)
            r['iota_over_sqrt_mxy'] = (r['iota'] / math.sqrt(g)) if okg else None
        a = [x for x in (rp['iota_plus_over_SigmaJ'], rm['iota_plus_over_SigmaJ']) if x is not None]
        b = [x for x in (rp['iota_plus_over_SigmaJ32'], rm['iota_plus_over_SigmaJ32']) if x is not None]
        f = lambda v, fmt="%.3g": (fmt % v) if v is not None else "—"
        e6 = rp['sym_iota'] / rp['eps'] ** 6
        flip = ("＊+" if rp.get('e2_flip') else "") + ("＊−" if rm.get('e2_flip') else "")
        print("| %s | %.4g | %.3e | %.3e | %.3e | %+.3e | %+.3e | %+.1e | %s | %s | %s | %.4g | %+.4f | %s |" % (key, rp['eps'], rp['SigmaJ'], rm['SigmaJ'], rp['m_pi'], rp['iota'], rm['iota'], base['iota'],
              f(max(a) if a else None), f(max(b) if b else None), f(rp['iota_over_sqrt_mxy']), e6, rp['e2_slack'], flip))
        s = summ.setdefault(key, dict(maxA=0, maxB=0, maxT=-9))
        if a: s['maxA'] = max(s['maxA'], max(a))
        if b: s['maxB'] = max(s['maxB'], max(b))
        for r in (rp, rm):
            if r['iota_over_sqrt_mxy'] is not None: s['maxT'] = max(s['maxT'], r['iota_over_sqrt_mxy'])
print()
print("走査の最大（配置ごと、ε‖u‖∞ ≤ 0.8、±ε）: ι⁺/ΣJ, ι⁺/ΣJ^1.5, ι/√(mxy)")
for key, s in summ.items(): print(key, "%.4g %.4g %.4g" % (s['maxA'], s['maxB'], s['maxT']))
print("全体の走査の最大:", max(s['maxA'] for s in summ.values()), max(s['maxB'] for s in summ.values()), max(s['maxT'] for s in summ.values()))
suite = json.load(open("numbers_suite.json"))['rows']
json.dump(dict(rows=rows + suite), open("numbers.json", "w"), indent=1, ensure_ascii=False)
print("numbers.json rows:", len(rows) + len(suite), " ids unique:", len(set(r['id'] for r in rows + suite)) == len(rows) + len(suite))
