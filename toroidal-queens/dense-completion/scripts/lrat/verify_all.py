"""Replay every archived pair and check hashes, case coverage and metadata."""
from collections import Counter
from itertools import combinations
from tempfile import TemporaryDirectory
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
expected = {f'n7-{i:02}' for i in range(11)} | {f'n8-{i:02}' for i in range(14)}
expected |= {f'n10-{r:02}-'+''.join(map(str,s)) for r in range(12) for s in combinations(range(1,8),4)}
expected |= {f'slope25-{i:02}' for i in range(16)}
for v in ('0-1-7','1-1-2','1-1-3','1-1-7','1-3-4','1-3-7','1-5-7'):
    expected |= {f'period25-{v}-{i:02}' for i in range(26)}


def digest(p):
    with p.open('rb') as inp:
        return hashlib.file_digest(inp,'sha256').hexdigest()


def verify():
    if not __debug__:
        sys.exit('assertions must be enabled')
    manifest = here/'manifest.json'
    create = sys.argv[1:]==['--write-manifest']
    saved = {} if create else {r['case']:r for r in json.loads(manifest.read_text())['cases']}
    dirs = {p.name:p for p in (here/'cases').iterdir() if p.is_dir()}
    assert set(dirs)==expected and (create or set(saved)==expected)
    rows = []
    with TemporaryDirectory() as tmp:
        for name,path in sorted(dirs.items()):
            r = json.loads((path/'case.json').read_text())
            assert r['case']==name and r['solver_exit']==20 and r['status']=='PASS'
            assert create or r==saved[name]
            cnf,proof = (Path(tmp)/s for s in ('input.cnf','proof.lrat'))
            for out,key in [(cnf,'cnf_sha256'),(proof,'lrat_sha256')]:
                archive=path/(out.name+'.gz')
                assert digest(archive)==r['gzip_sha256'][archive.name], archive
                with gzip.open(archive,'rb') as inp, out.open('wb') as dst:
                    shutil.copyfileobj(inp,dst)
                assert digest(out)==r[key], name
            with cnf.open() as f:
                assert f.readline().split()==['p','cnf',str(r['variables']),str(r['clauses'])]
            with proof.open('rb') as f:
                assert sum(1 for _ in f)==r['proof_lines']
            subprocess.run([here/'verify_lrat',cnf,proof],stdout=subprocess.DEVNULL,check=True)
            rows.append(r)
            print(name,'PASS',flush=True)
    if create:
        manifest.write_text(json.dumps(dict(format=1,cases=rows),indent=2)+'\n')
    print(len(rows),'verified;',dict(Counter(r['case'].split('-')[0] for r in rows)))


if __name__=='__main__':
    verify()
