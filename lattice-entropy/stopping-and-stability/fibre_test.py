"""Test the iid square-density fibre in the stopping comparison at eta=1/9."""
from lattice_laws import H, gauss1, norm, ruzsa, uniform_box


def evaluate(name, law):
    p = norm(law)
    fibre = norm({point: mass**2 for point, mass in p.items()})
    k = ruzsa(p, p)
    k_fibre = ruzsa(fibre, fibre)
    cost = ruzsa(p, fibre)
    violation = k - (2/9)*cost - k_fibre
    print(f"{name},{H(p):.12g},{k:.12g},{k_fibre:.12g},{cost:.12g},{violation:.12g}")


if __name__ == "__main__":
    print("law,H,k,k_fibre,d_to_fibre,violation")
    for t in (0.2, 0.1, 0.01, 0.0001):
        evaluate(f"symmetric_dust_{t}", {(0,):1-2*t, (1,):t, (-1,):t})
    for t in (0.1, 0.01, 0.0001):
        evaluate(f"one_sided_dust_{t}", {(0,):1-2*t, (1,):t, (2,):t})
    for t in (0.1, 0.001):
        evaluate(f"powers_dust_{t}", {(0,):1-t, **{(5**j,):t/8 for j in range(8)}})
    for width in (0.35, 0.5, 0.6, 0.8, 1.0, 1.5, 3.0):
        evaluate(f"gaussian_{width}", gauss1(width, R=int(7*width)+2))
    evaluate("fair_bernoulli", uniform_box(2))
    evaluate("uniform_12", uniform_box(12))
    evaluate("uniform_powers", {(5**j,):1/8 for j in range(8)})
