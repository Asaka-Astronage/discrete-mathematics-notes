"""Outward interval checks for the full-support Bernoulli saddle at eta=1/9."""
from mpmath import iv

iv.dps = 50
one = iv.mpf(1)
eta = one/9
r = one/50
c = (1+eta)/2


def xor_probability(x,y):
    return x+y-2*x*y


def entropy(x):
    return -x*iv.ln(x)-(1-x)*iv.ln(1-x)


def slope(x):
    return iv.ln((1-x)/x)


def distance(x,y):
    return entropy(xor_probability(x,y))-(entropy(x)+entropy(y))/2


def gradient(p):
    return ((1-2*p)*slope(xor_probability(p,p))
            +eta*(1-2*r)*slope(xor_probability(p,r))-c*slope(p))


def inside(value, low, high):
    assert value > iv.mpf(low) and value < iv.mpf(high), value


def main():
    low, high = "0.13991960152674198", "0.13991960152674199"
    assert gradient(iv.mpf(low)) > 0 and gradient(iv.mpf(high)) < 0
    p = iv.mpf([low,high])
    u, v = xor_probability(p,p), xor_probability(p,r)
    diagonal = c/(p*(1-p)) - (1-2*p)**2/(u*(1-u)) - eta*(1-2*r)**2/(v*(1-v))
    mixed = -2*slope(u) - (1-2*p)**2/(u*(1-u))
    k = distance(p,p)
    tau = k + 2*eta*distance(p,r)
    inside(diagonal, "0.9939", "0.9941")
    inside(diagonal+mixed, "-4.142", "-4.141")
    inside(diagonal-mixed, "6.129", "6.130")
    inside(k, "0.14704981", "0.14704982")
    inside(tau, "0.18676235", "0.18676236")
    inside(eta*entropy(r), "0.01089323", "0.01089324")
    inside(eta*(iv.ln(2)-entropy(r)), "0.06612311", "0.06612313")
    for name,value in (("p",p),("k",k),("tau",tau),("H11",diagonal),
                       ("diagonal eigenvalue",diagonal+mixed),("antisymmetric eigenvalue",diagonal-mixed)):
        print(name, value)


if __name__ == "__main__":
    main()
