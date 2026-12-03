"""Audit the completed exhaustive logs and print disjoint counts by n."""
from collections import defaultdict
from itertools import chain
import json
from math import comb
from pathlib import Path


def counts(n, width):
    if width < 0:
        return (0, 0, 0)
    size = n+width
    total = comb(size, n)
    even = (size+1)//2
    uniform = comb(even, (n+1)//2)*comb(size-even, n//2)
    return total, uniform, total-uniform


def records(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line]


def main():
    root = Path(__file__).resolve().parent
    author = records(root/'author.jsonl')
    assert author == records(root/'dual_author.jsonl')
    intervals = defaultdict(list)
    for path in chain([root/'author.jsonl',root/'dual_tall.jsonl'], sorted(root.glob('outside*.jsonl'))):
        for row in records(path):
            n = row['n']
            lo, hi = row['first_part']
            upper, lower = counts(n, hi), counts(n, lo-1)
            assert tuple(a-b for a,b in zip(upper,lower)) == tuple(row[k] for k in ('total','uniform','zero'))
            intervals[n].append((lo,hi))
    for path in sorted(root.glob('full*.jsonl')):
        lines = records(path)
        if not lines or not lines[-1].get('completed'):
            continue
        row = lines[-1]
        assert all(line['mode']=='joint' and line['negative']==0 for line in lines[:-1])
        n, hi, baseline = row['n'],row['width'],row['baseline']
        assert counts(n,hi) == tuple(row[k] for k in ('total','uniform','zero'))
        intervals[n].append((baseline+1,hi))
    totals = [0]*3
    print('n width total uniform zero')
    for n, pieces in sorted(intervals.items()):
        maximum = -1
        for lo, hi in sorted(pieces):
            assert lo <= maximum+1, (n, lo, maximum)
            maximum = max(hi, maximum)
        result = counts(n, maximum)
        print(n, maximum, *result)
        totals = [a+b for a,b in zip(totals,result)]
    print('all',*totals)
    print('author',*(sum(row[k] for row in author) for k in ('total','uniform','zero')))


if __name__=='__main__':
    main()
