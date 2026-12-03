"""Certify every three-variable numerator for a box via its parity blocks."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import comb
import json
from pathlib import Path
from project import check, degree
from slices import denominator


def read_log(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()]


def matches(entry,rows):
    d=max(map(degree,rows))
    stride=1+max(sum(denominator(row))-degree(row) for row in rows)
    return (entry.get('mode')=='joint' and entry.get('negative')==0
            and entry.get('N')==max(map(max,rows))
            and entry.get('rank')==max(map(len,rows))
            and entry.get('max_degree')==d
            and entry.get('alpha')==stride and entry.get('gamma')==stride*(d+1)
            and entry.get('u')==1 and entry.get('v')==1
            and entry.get('blocks')==len(rows))


def certify(n,width,base_width,from_degree=0,join_tail=None,subbox=None,prefix_log=None):
    N=n+width-1
    groups=defaultdict(list)
    for p in [0,1]:
        m=len(range(p,n,2))
        if m<2:
            continue  # All scalar blocks satisfy the polynomial recurrence (6).
        for rows in combinations(range(p,N+1,2),m):
            if rows[-1]<n+base_width and base_width>=0:
                continue  # These block signs were checked in the baseline box.
            groups[degree(rows)//3,max(rows)//5].append(rows)
    ordered=[groups[key] for key in sorted(groups)]
    if subbox is not None:
        prefix=read_log(prefix_log)
        assert base_width<=subbox<=width and len(prefix)<=len(ordered)
        assert all(matches(entry,rows) for entry,rows in zip(prefix,ordered))
        assert all(max(row)>=n+subbox for group in ordered[len(prefix):] for row in group)
        for entry in prefix:
            print(json.dumps(entry),flush=True)
        width=subbox
        N=n+width-1
    elif join_tail:
        prefix,tail = map(read_log,join_tail)
        before=[rows for rows in ordered if degree(rows[0])//3*3<from_degree]
        after=ordered[len(before):]
        assert len(prefix)>=len(before) and len(tail)==len(after)
        combined=prefix[:len(before)]+tail
        assert all(matches(entry,rows) for entry,rows in zip(combined,ordered))
        for entry in combined:
            print(json.dumps(entry),flush=True)
    else:
        for rows in ordered:
            if degree(rows[0])//3*3>=from_degree:
                check(rows,None,None,1,1)
        if from_degree:
            return
    ev=len(range(0,N+1,2))
    od=len(range(1,N+1,2))
    nz=comb(ev,(n+1)//2)*comb(od,n//2)
    print(json.dumps(dict(completed=True,n=n,width=width,baseline=base_width,
                          total=comb(n+width,n),uniform=nz,zero=comb(n+width,n)-nz)),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n',required=True,type=int)
    ap.add_argument('--width',required=True,type=int)
    ap.add_argument('--baseline',type=int,default=-1)
    ap.add_argument('--from-degree',type=int,default=0,help='first multiple-of-three degree band to check')
    ap.add_argument('--join-tail',nargs=2,metavar=('PREFIX_LOG','TAIL_LOG'))
    ap.add_argument('--subbox',type=int)
    ap.add_argument('--prefix-log')
    args=ap.parse_args()
    if args.from_degree<0 or args.from_degree%3:
        ap.error('--from-degree must be a nonnegative multiple of three')
    if (args.subbox is None)!=(args.prefix_log is None):
        ap.error('--subbox and --prefix-log must be used together')
    certify(args.n,args.width,args.baseline,args.from_degree,args.join_tail,args.subbox,args.prefix_log)
