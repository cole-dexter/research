"""Exact regressions for sparse rectangular inputs and a saturated parallelogram."""
from itertools import combinations, product
from random import Random


def axis(k, integral):
    return range(k + integral)


def weight4(site, integral, shape):
    def twice(j, zero, length):
        return 1 if zero and j in (0, length) else 2

    return twice(site[0], integral[0], shape[0]) * twice(site[1], integral[1], shape[1])


def rectangle(shape, integral):
    return set(product(*(axis(length, zero) for length, zero in zip(shape, integral))))


def corners(shape):
    return set(product(*((0, length) for length in shape)))


def add(a, b):
    return {(x + z, y + w) for x, y in a for z, w in b}


def masks(optional):
    for size in range(len(optional) + 1):
        yield from map(set, combinations(sorted(optional), size))


def local_check():
    cases = 0
    for h, k in ((1, 1), (1, 2), (2, 2), (1, 4), (2, 3), (3, 3), (4, 4)):
        for integral in product((True, False), repeat=2):
            X = rectangle((h, k), integral)
            mandatory = corners((h, k)) if all(integral) else set()
            if len(X - mandatory) > 16:
                continue
            anchors = add(corners((h, k)), rectangle((1, 1), integral))
            for optional in masks(X - mandatory):
                X0 = mandatory | optional
                output = add(X0, corners((1, 1))) | anchors
                a4 = sum(weight4(p, integral, (h, k)) for p in X0)
                w4 = sum(weight4(p, integral, (h+1, k+1)) for p in output)
                if a4 == 4 * h * k:
                    assert w4 == 4 * (h + 1) * (k + 1)
                else:
                    gain4 = w4 - a4 - 4
                    assert gain4 >= 0 and gain4 ** 2 >= 16 * (a4 + 4), (k, integral, X0)
                cases += 1
    return cases


def group(q, generators):
    """Residues of the superlattice in coordinates with denominator q."""
    result = {(0, 0)}
    for x, y in generators:
        result = {((a + j*x) % q, (b + j*y) % q) for a, b in result for j in range(q)}
    return result


def actual_check():
    """Build full physical sumsets, including transfers across residue classes."""
    rng = Random(42173)
    total = 0
    for q, gens in ((1, []), (2, [(1, 1)]), (3, [(1, 0)]), (5, [(1, 2)]),
                    (6, [(1, 2), (0, 3)]), (3, [(1, 0), (0, 1)])):
        H = group(q, gens)
        def sites(shape):
            return {(q*x+h, q*y+j) for h, j in H
                    for x, y in rectangle(shape, (h == 0, j == 0))}

        def bycoset(points, shape):
            values = {h: 0 for h in H}
            for x, y in points:
                h, j = x % q, y % q
                values[h, j] += weight4((x // q, y // q), (h == 0, j == 0), shape)
            return values

        def tau(points, shape):
            width, height = shape
            interior = sum(0 < x < width*q and 0 < y < height*q for x, y in points)
            return len(points) + interior - 2

        B = sites((1, 1))
        for h, k in ((1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (1, 3), (2, 4), (5, 3)):
            shape = (h, k)
            output_shape = (h + 1, k + 1)
            full = sites(shape)
            mandatory = corners((h*q, k*q))
            optional = full - mandatory
            if len(optional) <= 10:
                cases = masks(optional)
            else:
                cases = [set(), optional]
                for _ in range(30):
                    density = rng.random()
                    cases.append({p for p in sorted(optional) if rng.random() < density})
            for chosen in cases:
                A = mandatory | chosen
                C = add(A, B)
                ac = bycoset(A, shape)
                wc = bycoset(C, output_shape)
                assert min(wc.values()) >= max(ac.values())
                a4, w4 = sum(ac.values()), sum(wc.values())
                assert a4 == 2*tau(A, shape) and w4 == 2*tau(C, output_shape)
                assert tau(B, (1, 1)) == 2*len(H)
                d = len(H)
                M4 = max(ac.values())
                # w-a-d >= d*sqrt(M4/4) + a/sqrt(M4/4).
                gain4 = w4 - a4 - 4*d
                assert gain4 >= 0 and gain4**2 * M4 >= 4*(d*M4 + a4)**2
                assert gain4**2 >= 16*d*a4
                assert (gain4**2 == 16*d*a4) == (h == k and A == full)
                total += 1
    return total


def nongrid_example():
    # True physical coordinates in Z², with Q′ spanned by (1, 0) and (3, 7).
    def sites(k):
        return {(x, y) for y in range(7*k + 1) for x in range(4*k + 1)
                if 0 <= 7*x - 3*y <= 7*k}

    def boundary(p, k):
        x, y = p
        return y in (0, 7*k) or 7*x - 3*y in (0, 7*k)

    def counts(S, k):
        b = sum(boundary(p, k) for p in S)
        return len(S), len(S)-b, 2*len(S)-b-2

    # Sparse 5Q′, including all four corners. A central band is omitted.
    A = {(0, 0), (5, 0), (15, 35), (20, 35)}
    A |= {(x, y) for x, y in sites(5)
          if (x+2*y) % 5 in (0, 1) and (y < 7 or y > 28)}
    Bprime = sites(1)
    B = sites(2)
    assert add(Bprime, Bprime) == B
    C1, C = add(A, Bprime), add(A, B)
    assert C == add(C1, Bprime)
    assert len(sites(7) - C) == 72
    found = [counts(A, 5), counts(Bprime, 1), counts(B, 2), counts(C1, 6), counts(C, 7)]
    assert found == [(30, 24, 52), (10, 6, 14), (33, 25, 56), (155, 141, 294), (286, 264, 548)]
    for a, b, c in ((found[0], found[1], found[3]),
                  (found[3], found[1], found[4]), (found[0], found[2], found[4])):
        extra = c[2]-a[2]-b[2]
        assert extra >= 0 and extra*extra >= 4*a[2]*b[2]
    return found


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    print(f"{local_check()} local weighted cell profiles")
    print(f"{actual_check()} entire lattice-pair regressions")
    print("Non-grid example (size, interior, tau) for A, B′, B, A+B′, A+B:",
          nongrid_example())
