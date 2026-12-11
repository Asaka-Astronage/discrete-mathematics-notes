"""Small positive and negative tests of the proof rules and parser."""
from pathlib import Path
import subprocess
import tempfile

checker = Path(__file__).resolve().with_name('verify_lrat')
base = 'p cnf 2 3\n-1 2 0\n2 0\n-2 0\n'
def check(name, proof, expected, cnf=base):
    with tempfile.TemporaryDirectory() as tmp:
        a, b = (Path(tmp)/s for s in ('input','proof'))
        a.write_text(cnf)
        b.write_text(proof)
        result = subprocess.run([checker,a,b],capture_output=True)
        if (result.returncode==0)!=expected:
            raise AssertionError((name,result))
        print(name, 'accepted' if expected else 'rejected')

check('RUP', '4 0 2 3 0\n', True)
check('RAT resolvent', '4 1 0 -1 2 0\n5 0 2 3 0\n', True)
check('blocked RAT', '4 1 -2 0 -1 0\n5 0 2 3 0\n', True)
check('vacuous RAT fresh variable', '4 3 0 0\n5 0 2 3 0\n', True)
check('shared propagation before RAT', '4 1 0 2 -1 0\n5 0 2 3 0\n', True)
check('deletion', '3 d 1 0\n4 0 2 3 0\n', True)
check('corrupt hint', '4 0 1 3 0\n', False)
check('missing input clause', '4 0 2 3 0\n', False, base.replace('-2 0\n',''))
check('missing RAT candidate', '4 1 0 0\n5 0 2 3 0\n', False)
check('failed RAT resolvent', '4 1 0 -1 0\n5 0 2 3 0\n', False)
check('deleted hint', '3 d 2 0\n4 0 2 3 0\n', False)
check('incomplete proof', '4 1 0 -1 2 0\n', False)
check('empty clause with no conflict', '4 0 0\n', False)
check('garbage after empty clause', '4 0 2 3 0\n5 0 x\n', False)
