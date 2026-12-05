"""Interval verification of the specified three-cell conditioning comparison."""
from collections import defaultdict
from mpmath import iv

iv.dps = 55
I = iv.mpf
b, beta, e3, e4, mixing, scale = map(I, (
    "12.903176648769723", "2.0504804670333363", "-0.020732305412660676",
    "-0.003925941412072845", "0.14247081916518445", "1.7030520647348641"))


def normalized(weights):
    total = sum(weights.values())
    return {x: value / total for x, value in weights.items()}


def entropy(masses):
    return -sum(v * iv.ln(v) for v in masses if v > 0)


base = {}
for x in range(-74, 75):
    u = I(x) / (I("0.8") * b)
    perturb = (e3*(u**3-3*u) + e4*(u**4-6*u*u+3))*iv.exp(-u*u/8)
    factor = 1 + perturb
    floor = I("0.02")
    if factor < floor:
        factor = floor
    else:
        assert factor >= floor
    base[x] = iv.exp(-(abs(I(x)/b)**beta)) * factor
base = normalized(base)
wide = normalized({x: iv.exp(-I(x*x)/(2*(b*scale)**2)) for x in range(-111,112)})
law = {x: mixing*v + (1-mixing)*base.get(x,0) for x,v in wide.items()}
joint, difference, labels = (defaultdict(lambda: I(0)) for _ in range(3))
for x,px in law.items():
    left = (x > 38) - (x < -38)
    labels[left] += px
    for y,py in law.items():
        right = (y > 38) - (y < -38)
        joint[x-y,left,right] += px*py
        difference[x-y] += px*py
slack = entropy(joint.values()) - entropy(difference.values()) - I(8)/9*entropy(labels.values())
assert I("-0.005630615989") < slack and slack < I("-0.005630615987"), slack
print("Three-cell slack =",slack)
