"""Audit all public theorem declarations in the project and check the compiler output."""
from pathlib import Path
import re
import subprocess

here=Path(__file__).resolve().parent
declarations=[]
for f in sorted((here/'ToroidalQueens').glob('*.lean')):
    declarations.extend('ToroidalQueens.'+s for s in re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',f.read_text(),re.M))
declarations.sort()
assert len(set(declarations))==len(declarations)
(here/'VerifyAxioms.lean').write_text('module\nimport ToroidalQueens\n\n'+''.join('#print axioms '+s+'\n' for s in declarations))
p=subprocess.run(['lake','env','lean','VerifyAxioms.lean'],cwd=here,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(here/'verify_axioms.log').write_text(p.stdout)
p.check_returncode()
seen=set()
for line in p.stdout.splitlines():
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
    if not m or not set((m[2] or '').split(', '))- {''} <= {'propext','Classical.choice','Quot.sound'}:
        raise ValueError(line)
    seen.add(m[1])
assert seen==set(declarations)
print(len(seen),'theorems audited')
