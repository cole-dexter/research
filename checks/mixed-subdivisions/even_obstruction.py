"""Finite arithmetic checks for the integer and real partner constructions in Paper IV.

Python 3.10+, standard library. Small boxes are enumerated exactly. For the
large simplex examples only the bounds are compared, without constructing
the point sets. The geometric cell-count proof is separate.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def primitive(v):
    # Keep antipodal directions distinct.
    g = gcd(*v)
    return tuple(x // g for x in v) if g else None


def simplex_edges(s):
    d = 2*s + 2
    # Group equal images to assign one orientation per nonzero edge direction.
    order = [*range(2, s+2), 0, 1, *range(s+2, d)]
    b = [(0,)*d] + [tuple(int(i == j) for i in range(d)) for j in order]
    images = [(p[0], p[1], -sum(p[s+2:])) for p in b]
    edges = Counter(primitive(tuple(y-x for x, y in zip(a, b)))
                    for a, b in combinations(images, 2))
    # The origin and y sites project together, as do the z sites.
    assert edges.pop(None) == comb(s+1, 2) + comb(s, 2)
    assert len(edges) == 6 and max(abs(v) for e in edges for v in e) == 1
    return edges


def rational_box(n, expected_size, expected_caps):
    triples = [(a, b, c) for a, b in product(range(1, n+1), repeat=2)
               if gcd(a, b) == 1 for c in range(n, 2*n)]
    sites = {(Fraction(a, c), Fraction(b, c)) for a, b, c in triples}
    assert len(sites) == len(triples) == expected_size
    assert n**3 <= 4*len(sites) and n**3 <= 8*(len(sites)-2)
    directions = list(simplex_edges(2)) + [(1, 2, 3), (1, 1, 3)]
    counts = []
    for eta in directions:
        bound = 4*n*max(map(abs, eta))
        # Recompute for every pivot, including negative pivots and zero images.
        for h in range(3):
            if not eta[h]:
                continue
            vectors = {tuple(eta[h]*p[j] - eta[j]*p[h] for j in range(3) if j != h)
                       for p in triples}
            assert max(abs(v) for w in vectors for v in w) <= bound
            rays = {primitive(w) for w in vectors} - {None}
            assert len(rays) == expected_caps[len(counts)] <= (2*bound+1)**2
            assert ((0, 0) in vectors) == (eta in triples)
        counts.append(len(rays))
    print(f"N={n}, planar sites={len(sites)}, directed ray counts={counts}")


def simplex_bound(s):
    d = 2*s + 2
    edges = simplex_edges(s)
    D = max(abs(v) for e in edges for v in e)
    C = 2**(2*d+1) * (21*s*3**(s-1) + 3 + (8*D+1)**2)
    # N^(s-1) > (8C)^d. Compare W <= C N^(s+2) to d T^((d-1)/d)
    # by taking d-th powers, using 8T >= N^(s+3).
    exponent = (d+s-2)//(s-1)
    N = (8*C)**exponent + 1
    assert N**(s-1) > (8*C)**d
    assert (s+3)*(d-1) - d*(s+2) == s-1
    W = C*N**(s+2)
    assert 8**(d-1)*W**d < d**d*N**((s+3)*(d-1))
    if s == 2:
        assert C == 1_720_320 and N == 6795092172806059404032739263335366656000001
    print(f"d={d}, standard simplex, C={C}, N={N}, strict gap verified")


def quotient(x, y):
    """Divide pairs representing a + b sqrt(2) by conjugation."""
    a, b = x
    c, d = y
    norm = c*c - 2*d*d
    return Fraction(a*c-2*b*d, norm), Fraction(b*c-a*d, norm)


def quadratic_box(n, expected):
    U = list(product(range(1, n+1), repeat=2))
    L = len(U)
    sums = {(a+c, b+d) for (a, b), (c, d) in product(U, repeat=2)}
    assert len(sums) == (2*n-1)**2
    ratios = {(a, b): quotient(a, b) for a, b in product(U, repeat=2)}
    slopes = Counter(ratios.values())
    fibers = Counter((ratios[a, c], ratios[b, c]) for a, b, c in product(U, repeat=3))
    energy = sum(v**3 for v in slopes.values())
    assert energy == sum(v*v for v in fibers.values()) <= 32*len(sums)**2*L
    assert L**6 <= len(fibers)*energy
    # eta=(1,sqrt(2),-1) gives (b-sqrt(2)*a,c+a). The second component
    # is positive, so the signed quotient determines a directed ray.
    first = {(b-2*v, w-a) for (a, v), (b, w) in product(U, repeat=2)}
    assert len(first) == (3*n-2)*(2*n-1)
    rays = {quotient((b-2*v, w-a), (c+a, z+v))
            for (a, v), (b, w), (c, z) in product(U, repeat=3)}
    assert len(rays) <= len(first)*len(sums)
    assert (len(fibers), energy, len(rays)) == expected
    print(f"Q(sqrt(2)), L={L}, sites={len(fibers)}, energy={energy}, rays={len(rays)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    rational_box(3, 21, [9, 9, 7, 10, 10, 10, 16, 15])
    rational_box(12, 1092, [123, 123, 91, 211, 166, 166, 416, 371])
    rational_box(24, 8616, [485, 485, 359, 898, 684, 684, 1876, 1619])
    for s in (2, 3, 4):
        simplex_bound(s)
    quadratic_box(2, (55, 88, 43))
    quadratic_box(3, (691, 873, 331))
    quadratic_box(4, (3547, 5800, 1208))
