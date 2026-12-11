"""Embed the explicit side-five line families on the order-25 board."""
from pathlib import Path
import json
for h in (4,5):
    raw=json.loads(Path(f'witnesses/phantom_5_{h}.json').read_text())
    lifted=[(v,[[5*x for x in p] for p in lines]) for v,lines in raw]
    Path(f'witnesses/phantom_25_{h}.json').write_text(json.dumps(lifted)+'\n')
