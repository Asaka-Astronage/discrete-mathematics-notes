"""Additional small-order witnesses in the scale table."""
from pathlib import Path
from itertools import product
import json
def save(name,p):Path('witnesses',name+'.json').write_text(json.dumps(p)+'\n')
save('small_2',[(0,0,0)]);save('small_3',[(0,0,0)])
save('small_4',[(a,b+2*a,2*b) for a,b in product(range(2),repeat=2)])
save('small_5',[(0,0,0),(0,1,2),(0,2,4),(1,3,1),(1,4,3),(2,1,1),(4,3,2)])
save('fourdim5',[(a,2*a%5,b,2*b%5) for a,b in product(range(5),repeat=2)])
