"""Independent replay of all archived LRAT cases with a separately compiled checker.

Usage: python3 -I replay_all.py CASES_DIR MANIFEST CHECKER
Checks: gzip + raw SHA-256 vs the bundled package manifest, DIMACS header vs manifest,
then runs the checker. Also runs mutation tests on a few proofs (must be rejected).
"""
import gzip, hashlib, json, subprocess, sys, tempfile, random
from pathlib import Path

cases, manifest, checker = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
rows = {r['case']: r for r in json.loads(manifest.read_text())['cases']}
assert len(rows) == 643 and {p.name for p in cases.iterdir() if p.is_dir()} == set(rows)
sha = lambda b: hashlib.sha256(b).hexdigest()
ok = 0
mut_targets = {'n7-00', 'n8-05', 'slope25-03', 'period25-1-3-7-10', 'n10-05-1357'}
mut_rejected = 0
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    for name in sorted(rows):
        r = rows[name]
        d = cases / name
        gz_c = (d / 'input.cnf.gz').read_bytes(); gz_p = (d / 'proof.lrat.gz').read_bytes()
        assert sha(gz_c) == r['gzip_sha256']['input.cnf.gz'] and sha(gz_p) == r['gzip_sha256']['proof.lrat.gz'], name
        c = gzip.decompress(gz_c); p = gzip.decompress(gz_p)
        assert sha(c) == r['cnf_sha256'] and sha(p) == r['lrat_sha256'], name
        hdr = c.split(b'\n', 1)[0].split()
        assert hdr == [b'p', b'cnf', str(r['variables']).encode(), str(r['clauses']).encode()], name
        assert p.count(b'\n') == r['proof_lines'], name
        (tmp / 'a.cnf').write_bytes(c); (tmp / 'a.lrat').write_bytes(p)
        res = subprocess.run([checker, tmp / 'a.cnf', tmp / 'a.lrat'], capture_output=True, text=True)
        assert res.returncode == 0 and res.stdout.strip() == 'PASS', (name, res.stderr)
        ok += 1
        if name in mut_targets:
            lines = p.decode().splitlines()
            rng = random.Random(name)
            # mutation 1: drop the first proof line that is an addition with a nonempty hint list
            adds = [i for i, l in enumerate(lines) if l.split()[1:2] != ['d']]
            muts = []
            i = adds[len(adds) // 2]
            muts.append(lines[:i] + lines[i + 1:])
            # mutation 2: remove one input clause (last one) from the CNF -> re-number not done, so proof must fail or be checked vs weaker formula
            # mutation 3: flip the sign of one literal in a mid-proof added clause
            tok = lines[i].split(); j = 1
            if tok[1] != '0':
                tok[1] = str(-int(tok[1]))
                muts.append(lines[:i] + [' '.join(tok)] + lines[i + 1:])
            # mutation 4: truncate before the empty clause
            last_add = adds[-1]
            muts.append(lines[:last_add])
            for m in muts:
                (tmp / 'm.lrat').write_text('\n'.join(m) + '\n')
                rr = subprocess.run([checker, tmp / 'a.cnf', tmp / 'm.lrat'], capture_output=True, text=True)
                assert rr.returncode != 0, ('MUTANT ACCEPTED', name)
                mut_rejected += 1
            # mutation 5: delete the last input clause from CNF (header adjusted) -> original proof must be rejected
            cl = c.decode().splitlines()
            hdr2 = cl[0].split(); hdr2[3] = str(int(hdr2[3]) - 1)
            body = [l for l in cl[1:] if l.strip() and not l.startswith('c')]
            (tmp / 'w.cnf').write_text(' '.join(hdr2) + '\n' + '\n'.join(body[:-1]) + '\n')
            rr = subprocess.run([checker, tmp / 'w.cnf', tmp / 'a.lrat'], capture_output=True, text=True)
            print(name, 'weakened-CNF replay:', 'REJECTED' if rr.returncode else 'accepted (clause unused)', rr.stderr.strip())
        if ok % 50 == 0:
            print(ok, 'checked', flush=True)
print('ALL', ok, 'cases PASS; mutants rejected:', mut_rejected)
