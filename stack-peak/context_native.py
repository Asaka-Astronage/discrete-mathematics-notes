"""Optional single-threaded C batch kernel for contexts.py (ctypes, no packages)."""
from array import array
from ctypes import CDLL, POINTER, byref, c_size_t, c_uint32, c_uint64, c_uint
from itertools import islice
from pathlib import Path

from matchings import unpack


def evaluate(forms,states,enc,height):
    if enc.n>40:
        raise ValueError('64-bit coefficient bound requires n <= 40')
    degrees=(enc.n-1)//2+1
    library=CDLL(str(Path(__file__).resolve().with_name('context_batch.dylib')))
    batch=library.context_batch
    batch.argtypes=[POINTER(c_uint64),POINTER(c_uint32),c_size_t,
                    POINTER(c_uint64),c_size_t,c_uint,c_uint,
                    POINTER(c_size_t),POINTER(c_size_t)]
    states=list(states)
    data=array('Q')
    offsets=array('I',[0])
    for state in states:
        for h in range(height):
            row=state & enc.low
            for k,coef in enumerate(unpack(row,enc.w)):
                if coef:
                    if coef>=1<<48 or k>=degrees:
                        raise ValueError('state digit exceeds native fields')
                    data.append((h<<56)+(k<<48)+coef)
            state>>=enc.stride
        assert not state
        offsets.append(len(data))
    native_data=(c_uint64*len(data)).from_buffer(data)
    native_offsets=(c_uint32*len(offsets)).from_buffer(offsets)
    it=iter(forms)
    count=0
    while sub:=list(islice(it,300)):
        buf=array('Q')
        for L in sub:
            for q in L:
                co=unpack(q,enc.w)
                # Degrees beyond the output range do not enter a tested coefficient.
                co=co[:degrees]
                buf.extend(co)
                buf.extend([0]*(degrees-len(co)))
        raw=(c_uint64*len(buf)).from_buffer(buf)
        bf,bs=c_size_t(),c_size_t()
        if batch(native_data,native_offsets,len(states),raw,len(sub),height,
                 degrees,byref(bf),byref(bs)):
            raise ValueError(dict(n=enc.n,state=states[bs.value],linear_form=sub[bf.value]))
        count+=len(sub)*len(states)
        del raw
    return count
