import json
d = json.load(open("numbers.json"))['rows']; c4 = json.load(open("numbers_cos4.json"))['rows']
have = {r['id'] for r in d}; rows = d + [r for r in c4 if r['id'] not in have]
for r in rows:
    herm = r['direction1'].startswith('h') or r['direction2'].startswith('h')
    for kk in ('c2_SigmaJ', 'c2_m'):
        if r.get(kk) is not None and abs(r[kk]) < 0.01: r[kk] = None
    if herm: r['c4_unstable'] = True
    for kk in ('c2_SigmaJ', 'c4_SigmaJ', 'c2_m', 'c4_m', 'odd_part', 'm_pi_base'): r.setdefault(kk, None)
assert len({r['id'] for r in rows}) == len(rows)
json.dump(dict(rows=rows), open("numbers.json", "w"), indent=1, ensure_ascii=False); print(len(rows))
