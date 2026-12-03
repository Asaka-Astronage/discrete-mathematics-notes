"""Independent checks of the integer identities used by the partial proofs."""
from collections import Counter
from fractions import Fraction as F
from math import comb
import json

from fixed_weights import truncated_difference, valuation
from search import weighted_row


def weighted_terms(n, a, power):
    return [(comb(n, j) * a**j)**power for j in range(n+1)]


def audit():
    counts = Counter()
    for m in range(2, 25):
        for a in range(1, 7):
            for power in range(1, 9):
                direct = weighted_terms(m, a, power)
                if direct != [z**power for z in weighted_row(m, a)]:
                    raise ArithmeticError("weighted row")
                values = [F(sum(direct[:r+1]), sum(weighted_terms(r,a,power)))
                          for r in range(m+1)]
                top = [i for i,v in enumerate(values) if v == max(values)]
                k = a*(m+1)//(2*a+1)
                if len(top) != 1 or top[0] not in (k,k+1):
                    raise ArithmeticError(f"two-point check {(m,a,power,top)}")
                counts["literal_fraction_rows"] += 1
    for n in range(2, 70):
        for a,p in ((3,3), (5,5), (7,7), (9,3), (15,3), (21,7)):
            for power in (3,4,6,9,10,12):
                T = a**power
                difference = (sum(weighted_terms(n,a,power)) - sum(weighted_terms(n-1,a,power)))//T
                d = valuation(a,p)*power
                for precision in (1, 4, 9, 17, 25):
                    if truncated_difference(n,a,power,p,precision,d) != difference % (p**precision):
                        raise ArithmeticError("truncation")
                # Compare the root step to all p digit choices using full sums.
                if n < 16 and n % p >= 2 and (n**power-(n-1)**power) % p == 0:
                    h = valuation(power,p)
                    slope = power*(n**(power-1)-(n-1)**(power-1))
                    for digit in range(p):
                        j = n + digit*p
                        shifted = (sum(weighted_terms(j,a,power))-sum(weighted_terms(j-1,a,power)))//T
                        if (shifted - difference - digit*p*slope) % p**(h+2):
                            raise ArithmeticError("lift digit")
                        counts["literal_lift_digits"] += 1
                counts["literal_truncated_residues"] += 5
    for n in range(1, 257):
        row = [comb(n,i) for i in range(n+1)]
        for power in (2,4,6,8):
            cnt = odd_sum = total = 0
            for c in row:
                total += c**power
                if c%2:
                    odd_sum += c**power
                    cnt += 1
                if valuation(odd_sum,2) != valuation(cnt,2):
                    raise ArithmeticError("odd submask prefix")
                if power > valuation(cnt,2) and valuation(total,2) != valuation(cnt,2):
                    raise ArithmeticError("even-power prefix")
                counts["binary_prefixes"] += 1
    for n in range(2, 17):
        for a in (3,5,7,11):
            b = a+1
            u, t = F(1,a), F(b,n)
            for exponent in (3,4):
                row = weighted_terms(n,a,exponent)
                den, prev = sum(row), sum(weighted_terms(n-1,a,exponent))
                A = n*(b**exponent*F(prev,den)-1)
                def moment(j):
                    return sum(F(v,den)*(t*(n-i)-1)**j for i,v in enumerate(row))
                if exponent == 3:
                    target = 1 - (2*(1-u*u)*moment(3)+(1+u**3)*moment(4))/t
                    left = A*(1-F(1,n))
                else:
                    target = F(3,2)-(5*(1-u*u)*moment(3)+5*(1+u**3)*moment(4)
                                      +F(3,2)*(1-u**4)*moment(5))/t
                    left = A*(1-F(3,2*n))
                if left != target:
                    raise ArithmeticError("centered moment identity")
                counts["rational_moment_identities"] += 1
    for n in (10**400+17, 2**1600-1):
        for a,p,power in ((3,3,6), (35,7,5)):
            precision = 160
            mod, d = p**precision, valuation(a,p)*power
            depth = 1+(precision-1)//d
            literal = sum(pow(a,power*(i-1),mod) *
                          (pow(comb(n,i),power,mod) - pow(comb(n-1,i),power,mod))
                          for i in range(1,depth+1)) % mod
            if literal != truncated_difference(n,a,power,p,precision,d):
                raise ArithmeticError("modular falling product")
            counts["large_binomial_truncations"] += 1
    for p in (3, 5, 7, 11):
        for k in (2, 3, 4):
            modulus = p**k
            roots = {pow(r,modulus//p,modulus) for r in range(2,p)}
            predicted = {z * pow(z-1,-1,modulus) % modulus for z in roots}
            literal = {n for n in range(modulus)
                       if pow(n,p-1,modulus) == pow(n-1,p-1,modulus)}
            if literal != predicted:
                raise ArithmeticError("common prime-power roots")
            counts["prime_power_root_sets"] += 1
    for a, p, power in ((3,3,6),(9,3,9),(15,5,10),(21,7,12)):
        for k in (12, 13):
            d = valuation(a,p)*power
            base, modulus = p**k, p**(2*k)
            for n in (2, 11, base-1, 2*base+5):
                def diff(x):
                    return truncated_difference(x,a,power,p,2*k,d)
                v = diff(n)
                slope = diff(n+base)-v
                for jump in (2, p, p*p+1, base-1):
                    if (diff(n+jump*base)-v-jump*slope) % modulus:
                        raise ArithmeticError("multiple-digit shift")
                    counts["block_lift_congruences"] += 1
    # Both quintic polynomial identities have degree at most 14.
    q_coeff = [473488, -758160, 758160, -427680, 136080, -19440]
    r_coeff = [170165, -637842, 1417377, -2153065, 2295145, -1740163,
               942180, -359550, 92835, -14730, 1095]
    for x in range(1, 17):
        def value(coeffs):
            return sum(c*x**j for j,c in enumerate(coeffs))
        f1, f2, f3 = (comb(x,i)**5 - comb(x-1,i)**5 for i in (1,2,3))
        u1 = value([162448, -792800, 1507840, -1371760, 656720])
        u2 = value([7717, -30547, 36277])
        if u1 != 311040*f2 + value(q_coeff)*f1:
            raise ArithmeticError("first quintic identity")
        if u2 != 311040*f3 + value(q_coeff)*f2 + value(r_coeff)*f1:
            raise ArithmeticError("second quintic identity")
        counts["quintic_polynomial_evaluations"] += 2
    print(json.dumps(counts))


if __name__ == "__main__":
    audit()
