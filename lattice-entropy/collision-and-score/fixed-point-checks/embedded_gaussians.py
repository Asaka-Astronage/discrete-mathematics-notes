"""Embedded finite products of discrete Gaussian laws, with and without digit factorization."""
from collections import defaultdict
from math import exp, fsum, isclose, log


def entropy(weights):
    return -fsum(p*log(p) for p in weights if p>0)


def convolution(a,b,sign):
    law = defaultdict(float)
    for i,pi in a.items():
        for j,pj in b.items():
            law[i+sign*j] += pi*pj
    return law


def statistics(d,sigma,L,R):
    weights = {j:exp(-j*j/(2*sigma*sigma)) for j in range(-R,R+1)}
    norm = fsum(weights.values())
    law = {j:w/norm for j,w in weights.items()}
    assert d==1 or (4*R<L and L%2==1)
    sums = convolution(law,law,1)
    k = d*(entropy(sums.values())-entropy(law.values()))
    bias = fsum((-1)**(j%2)*pj for j,pj in law.items())
    odd = (1-bias**(2*d))/2
    h_parity = entropy([odd,1-odd])
    delta = 2*k-h_parity
    # Enumerate the encoded integer differences separately for the smaller cases.
    if d<=2:
        encoded = {0:1.0}
        for i in range(d):
            encoded = convolution(encoded,{j*L**i:pj for j,pj in law.items()},1)
        diff = convolution(encoded,encoded,-1)
        direct_k = entropy(diff.values())-entropy(encoded.values())
        even = fsum(v for j,v in diff.items() if j%2==0)
        assert isclose(k,direct_k,abs_tol=1e-12)
        assert isclose(delta,2*direct_k-entropy([even,1-even]),abs_tol=1e-12)
    return k,delta,h_parity


if __name__ == "__main__":
    for case,golden in [((1,3,1,15),(.34657,0)),((2,2.5,61,10),(.69319,.69324)),
                        ((3,2,41,8),(1.03977,1.38640))]:
        k,delta,h_parity = statistics(*case)
        assert abs(k-golden[0])<5.1e-6 and abs(delta-golden[1])<5.1e-6
        print(f"d={case[0]} k={k:.9f} delta_KB={delta:.9f} H(parity)={h_parity:.9f}")
