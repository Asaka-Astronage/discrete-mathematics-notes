"""All even powers and odd weights in the order-two case (ORDER_TWO.md)."""
from collections import Counter
import json
from fixed_weights import M_CHECKED, exclude_roots, smallest_prime


def run():
    counts = Counter()
    per_power = {}
    for power in range(4, 80, 2):
        a = 3
        n = 0
        while a < 9 or a ** (2*power-3) <= 2**(2*power+3) * 3 * 10**12 * power**11:
            upper = 10**12 * (a+1)**3 * power**8
            if a**power <= 2 * power * upper:
                lower = a * (M_CHECKED+2) // (2*a+1) + 1
                p = smallest_prime(a)
                roots = [(p+1)//2]
                exclude_roots(a, p, power, roots, lower, upper, counts)
                n += 1
                counts["largest_weight_lifted"] = max(counts["largest_weight_lifted"], a)
            a += 2
        per_power[power] = n
    print(json.dumps(dict(even_powers_tested=[4, 78], counts=counts, weights_per_power=per_power)))


if __name__ == "__main__":
    run()
