import math

def cbase(c):
    # min(C^-(c), C^+(c)) の上界：c≤4 は本文の基底（C^-(1..4) ≤ 1,3,5,6、C^+ ≤ 2,4,6,7）、他は (37)
    tab = {1: 1, 2: 3, 3: 5, 4: 6}
    return tab[c] if c in tab else 4.5 * math.ceil(math.log2(c)) + 1

def phi(n): return sum(1 for x in range(1, n) if math.gcd(x, n) == 1)

def lam_tree(q):
    """補題5 (5.2) の奇素数冪の木の費用（構成どおり）"""
    p = min(d for d in range(2, q + 1) if q % d == 0); a = round(math.log(q, p))
    tot = 0.0; detail = []
    for b in range(a):
        M = p ** (a - b); units = [x for x in range(1, M) if math.gcd(x, M) == 1]
        seen = set(); orbits = []
        for u in units:
            if u in seen: continue
            orb = set(); fr = [u]
            while fr:
                x = fr.pop();
                if x in orb: continue
                orb.add(x); fr += [(2 * x) % M, (-x) % M]
            seen |= orb; orbits.append(sorted(orb))
        db = len(orbits[0]) // 2; rb = len(orbits)
        cost = rb * (4 * db - 3) + sum(cbase(min(o)) for o in orbits if 1 not in o)
        tot += cost; detail.append((b, M, len(units), db, rb, cost))
    tot += (a - 1) * cbase(p)
    return tot, detail

def lam_bound(q): return 17 / 4 * (q - 1) - 15 / 2

def coeffs(q, L):
    A = 3 * q * (q - 1) + q + q * q * L / (2 * (q - 1))
    B = 0.75 * q * q + q ** 3 * L / (4 * (q - 1))
    return A, B

def eta_star(q, L):
    A, B = coeffs(q, L); return 2 / (A + math.sqrt(A * A + 4 * B))
