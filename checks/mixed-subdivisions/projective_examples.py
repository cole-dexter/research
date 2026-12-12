"""Exact Cayley facets for the planar–segment join construction in dimension four.

Run with Python 3.10 or later. Only the standard library is needed.
These finite examples test the cell witnesses. Paper IV gives the
general geometric arguments.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, pairwise
from math import isqrt


@lru_cache(maxsize=None)
def det(rows):
    """Integer minors, expanding down the first column."""
    if not rows:
        return 1
    return sum((-1)**i * row[0] * det(tuple(r[1:] for j, r in enumerate(rows) if j != i))
               for i, row in enumerate(rows) if row[0])


def lower_facets(a, b, heights):
    base = [p + (0, 1) for p in a] + [p + (1, 1) for p in b]
    lifted = [row + (h,) for row, h in zip(base, heights, strict=True)]
    used, cells = set(), set()
    for indices in combinations(range(len(base)), 6):
        orientation = det(tuple(base[i] for i in indices))
        if not orientation:
            continue
        facet = tuple(lifted[i] for i in indices)
        # Each product equals orientation squared times the vertical residual.
        residual = min(orientation * det(facet + (p,))
                       for i, p in enumerate(lifted) if i not in indices)
        if residual < 0:
            continue
        assert residual > 0, "nonsimplicial lower facet"
        face = tuple(i for i in indices if i < len(a))
        partner = tuple(i - len(a) for i in indices if i >= len(a))
        cells.add((face, partner))
        used.update(indices)
    assert len(used) == len(base)
    det.cache_clear()
    return cells


# Coordinates (u,v,t,z). The chosen A facet through X and the initial
# endpoint of S has outward normal -dt. The order on B is by increasing
# -t. Use v* = -10 dt - dz inside the cone at X to get the heights 9,19.
B = ((0, 0, 0, 0), (0, 0, -1, -1), (1, 0, -2, 0),
     (0, 1, -3, 0), (0, 0, -4, 0))
HB = tuple(10**12 * h for h in (0, 0, 9, 19, 100))


def example(x, s, tau, expected_rays, expected_counts):
    n = len(x)
    a = tuple((u, v, 0, 0) for u, v in x) + tuple((0, 0, i, 1) for i in range(s+1))
    # The first B edge together with the line S kills t and z. The images
    # (u,v) are chosen to have integer lengths, including one zero image.
    hx, winners = [], {}
    for i, (u, v) in enumerate(x):
        q = u*u + v*v
        length = isqrt(q)
        assert length**2 == q
        h = 10**7*length + 10**4*(1+q) + i**3+7*i
        hx.append(h)
        if length:
            assert u > 0
            ray = Fraction(v, u)
            old = winners.get(ray)
            candidate = (Fraction(h, length), i)
            if old is None or candidate < old:
                winners[ray] = candidate
    order = [winners[r][1] for r in sorted(winners)]
    assert len(order) == expected_rays
    cells = lower_facets(a, B, tuple(hx) + tuple(i*i for i in range(s+1)) + HB)
    freq = Counter(len(face) - 1 for face, partner in cells)
    counts = tuple(freq[k] for k in range(5))
    assert counts == expected_counts, counts
    assert counts[0] == 1 and counts[4] == s*tau

    # The subdivision induced on X is read from the pure cells. Demand
    # both prescribed flag witnesses for every one of its triangles.
    triangles = {face[:3] for face, partner in cells if len(face) == 5}
    assert len(triangles) == tau
    for triangle in triangles:
        assert (triangle, (1, 2, 3)) in cells
        assert (triangle + (n,), (1, 2)) in cells

    # With the first B edge, each consecutive pair of ray winners occurs
    # on every interval. A repeated ray contributes only its chosen site.
    radial = {tuple(sorted((i, j))) + (k, k+1)
              for i, j in pairwise(order) for k in range(n, n+s)}
    assert {face for face, partner in cells
            if partner == (0, 1) and face[2] >= n} == radial
    assert len(radial) == (expected_rays-1)*s
    assert freq[3] >= len(radial) + tau and freq[2] >= tau and freq[1] >= 1

    # Explicit rational upper approximation to the fourth root.
    target_root = Fraction(isqrt(isqrt(tau*s*10**16))+1, 10**4)
    assert target_root**4 > tau*s
    mixed = 4*freq[3] + 6*freq[2] + 4*freq[1]
    assert mixed > 4*target_root**3 + 6*target_root**2 + 4*target_root
    print(f"N={n}, s={s}, tau={tau}, rays={len(order)}, "
          f"radial cells={len(radial)}, counts={counts}")


def ranges():
    # At tau >= 10,000, tau^(1/3) >= 20 and sqrt(tau) >= 100.
    assert 20**3 <= 10_000 and 100**2 <= 10_000
    a = Fraction(33, 25)
    assert a**4 > 3 and 4*a**3 + 6*a*a/20 + 4*a/400 < 10
    b, c = Fraction(149, 100), Fraction(707, 1000)
    assert b**4 < 5 and 2*c*c < 1
    assert b*(c-Fraction(3, 200)) > 1 + Fraction(3, 200) + Fraction(1, 10_000)
    print("Rational constants for the two uniform ranges passed.")


if __name__ == "__main__":
    example([(1, 0), (3, 4), (4, 3)], 1, 1, 3, (1, 3, 8, 7, 1))
    example([(1, 0), (3, 4), (4, 3), (5, 12), (12, 5)],
            3, 5, 5, (1, 3, 20, 37, 15))
    example([(0, 0), (1, 0), (2, 0), (3, 0), (3, 4), (6, 8), (4, 3)],
            2, 6, 3, (1, 6, 25, 36, 12))
    ranges()
