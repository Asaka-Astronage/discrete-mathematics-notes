"""Interval bounds with the last odd prime ranging over entire residue intervals."""
from fractions import Fraction as F
from math import prod
from boxes import abundance
from chains import certify_prime, exact_root, local


def solve_last(ps, initial_lo, initial_tail, start, rank, counts, hits, node_limit):
    parity = rank != -1
    special_last = rank == len(ps)
    stack = []
    for residue in (1, 3):
        ell = initial_lo[0]
        if special_last and residue == 3 and ell % 2:
            if not initial_tail[0]:
                continue
            ell += 1
        qlo = start + ((residue - start) % 4)
        stack.append(((ell, *initial_lo[1:], int(parity and not special_last)), initial_tail + (True,), qlo, None))
    while stack:
        lo, tail, qlo, qhi = stack.pop()
        counts["nodes"] += 1
        if node_limit and counts["nodes"] > node_limit:
            raise RuntimeError(f"node limit at {ps} {lo} {tail} q=[{qlo},{qhi}]")
        ell = lo[0]
        upper_ell = None if tail[0] else ell
        # A finite prime power in the prefix can force the last base.
        forced = None
        if not tail[0]:
            for p, k, movable in zip(ps, lo[1:], tail[1:]):
                if movable:
                    continue
                rem = local(p, ell + k, ell)
                if rem % 4 == 0:
                    forced = 0
                    break
                if rem % 2 == 0:
                    rem //= 2
                for s in ps:
                    while rem % s == 0:
                        rem //= s
                if rem > 1:
                    forced = rem
                    break
        if forced == 0:
            counts["divisibility"] += 1
            continue
        if forced is not None and qhi != qlo:
            # A prime power rem=q^j has a unique prime base. Keeping composite
            # exact roots as extra candidates is harmless.
            if forced < qlo:
                counts["divisibility"] += 1
                continue
            power, j = qlo, 1
            while power <= forced:
                root = exact_root(forced, j)
                if root is not None and root >= qlo and (qhi is None or root <= qhi) and (root-qlo)%4 == 0:
                    stack.append((lo, tail, root, root))
                power *= qlo
                j += 1
            counts["forced"] += 1
            continue
        if qhi == qlo:
            if forced is not None:
                rem = forced
                while rem % qlo == 0:
                    rem //= qlo
                if rem != 1:
                    counts["divisibility"] += 1
                    continue
            # Small composite singleton bases occur when splitting integer ranges.
            if qlo < 10_000_000 and not certify_prime(qlo):
                counts["composite"] += 1
                continue
        lower = prod(abundance(p, k, upper_ell) for p, k in zip(ps, lo[1:]))
        if qhi is not None:
            lower *= abundance(qhi, lo[-1], upper_ell)
        upper = prod(abundance(p, None if t else k, ell) for p, k, t in zip(ps, lo[1:], tail[1:]))
        upper *= abundance(qlo, None if tail[-1] else lo[-1], ell)
        if lower >= 2:
            if lower == 2 and not tail[0] and qhi is not None and certify_prime(qhi):
                hits.append((ps + (qhi,), lo))
            counts["above"] += 1
            continue
        if upper <= 2:
            if upper == 2 and not any(tail[1:]) and certify_prime(qlo):
                hits.append((ps + (qlo,), lo))
            counts["below"] += 1
            continue
        bases = ps + (qlo,)
        widths = []
        if tail[0]:
            widths.append((prod(abundance(p, k, ell) / abundance(p, k, None) for p, k in zip(bases, lo[1:])), 0))
        for i, (p, k) in enumerate(zip(bases, lo[1:]), 1):
            if tail[i]:
                widths.append((F(p, p-1) / abundance(p, k, upper_ell), i))
        if qlo != qhi:
            k = None if tail[-1] else lo[-1]
            high_factor = abundance(qlo, k, ell)
            low_factor = F(1) if qhi is None else abundance(qhi, k, ell)
            widths.append((high_factor / low_factor, -1))
        _, axis = max(widths)
        if axis == -1:
            cut = qlo + 4 * (max(1, qlo // 4) if qhi is None else (qhi - qlo) // 8)
            stack.append((lo, tail, cut+4, qhi))
            stack.append((lo, tail, qlo, cut))
        else:
            stride = 1
            if parity and axis == 0 and bases[rank] % 4 == 3:
                stride = 2
            if parity and axis > 0:
                stride = 4 if axis == rank + 1 and bases[rank] % 4 == 1 else 2
            rest = list(lo)
            rest[axis] += stride
            fixed = list(tail)
            fixed[axis] = False
            stack.append((tuple(rest), tail, qlo, qhi))
            stack.append((lo, tuple(fixed), qlo, qhi))
