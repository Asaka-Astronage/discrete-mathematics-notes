"""Single-threaded alternative to the integer products in excess.py."""
import argparse
import json
import time
from array import array
from ctypes import CDLL, POINTER, byref, c_uint64, c_size_t
from itertools import chain
from pathlib import Path

from excess import polynomials, trees


def certificate(minimum, maximum):
    lib=CDLL(str(Path(__file__).with_name('symbolic_batch.dylib').resolve()))
    kernel=lib.symbolic_difference
    kernel.argtypes=[POINTER(c_uint64),c_size_t]*3+[POINTER(c_size_t),POINTER(c_size_t),POINTER(c_uint64)]
    for e in range(minimum,maximum+1):
        if e*(2*e).bit_length()>63:
            raise ValueError('encoded monomial exceeds the key width')
        start=time.monotonic()
        peak=terms=checks=0
        for index,tree in enumerate(trees(e)):
            rows=polynomials(tree)
            data=[]
            for row in rows:
                if not all(0<v<2**64 for v in row.values()):
                    raise OverflowError('input coefficient')
                buf=array('Q',chain.from_iterable(row.items()))
                data.append((c_uint64*len(buf)).from_buffer(buf))
            for j in range(1,len(rows)-1):
                a,b,c=(sum(row.values()) for row in rows[j-1:j+2])
                if max(b*b,a*c)>=2**127:
                    raise OverflowError('signed 128-bit accumulator')
                count,positive,failure=c_size_t(),c_size_t(),c_uint64()
                status=kernel(data[j-1],len(rows[j-1]),data[j],len(rows[j]),data[j+1],len(rows[j+1]),
                              byref(count),byref(positive),byref(failure))
                if status:
                    raise RuntimeError(dict(excess=e,tree=index,j=j,status=status,monomial=failure.value))
                checks+=1;terms+=positive.value;peak=max(peak,count.value)
        print(json.dumps(dict(excess=e,trees=len(trees(e)),inequalities=checks,
                              positive_monomials=terms,max_dictionary=peak,
                              seconds=round(time.monotonic()-start,2))),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('min_e',type=int)
    parser.add_argument('max_e',type=int)
    args=parser.parse_args()
    certificate(args.min_e,args.max_e)
