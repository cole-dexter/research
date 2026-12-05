"""Exact checks of the finite sum and interior growth estimates in cross-sections.md."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from check_shared_difference import cross, hull, interiors, output


@cache
def polygon_data(vertices):
    edges = tuple(zip(vertices, vertices[1:] + vertices[:1]))
    area2 = sum(x * v - y * u for (x, y), (u, v) in edges)
    xs, ys = zip(*vertices)
    lattice = frozenset(
        (x, y)
        for x in range(min(xs), max(xs) + 1)
        for y in range(min(ys), max(ys) + 1)
        if all(cross(a, b, (x, y)) >= 0 for a, b in edges)
    )
    return area2, lattice


@cache
def translations(outer, inner):
    # Each admissible shift sends the chosen inner vertex to a site of the outer polygon.
    _, lattice = polygon_data(outer)
    x0, y0 = inner[0]
    return sum(
        all((x + u - x0, y + v - y0) in lattice for u, v in inner)
        for x, y in lattice
    )


def check_pair(a, b):
    p, q = map(lambda s: tuple(hull(s)), (a, b))
    area_p, full_a = polygon_data(p)
    area_q, full_b = polygon_data(q)
    e, f = translations(p, q), translations(q, p)
    c = output(a, b)
    area_sum, _ = polygon_data(tuple(hull(c)))
    mixed = (area_sum - area_p - area_q) // 2
    assert 2 * mixed == area_sum - area_p - area_q
    n, m = len(a), len(b)
    if a == full_a and b == full_b:
        assert len(c) >= n + m - 1 + min(mixed, n + m - 3 - e - f)
    i, j = len(interiors(a)), len(interiors(b))
    if e or f or min(i, j) == 0:
        return False
    ic = len(interiors(c))
    assert len(c) >= n + m - 1 + min(mixed, n + m - 3)
    assert ic >= i + j + min(mixed, max(i + m - 2, n + j - 2))
    triangle_a, triangle_b = n + i - 2, m + j - 2
    excess = len(c) + ic - 2 - triangle_a - triangle_b
    assert excess > 0 and excess ** 2 > 4 * triangle_a * triangle_b
    return True


def main():
    grid = tuple(product(range(3), repeat=2))
    supports = []
    for size in range(3, len(grid) + 1):
        for subset in combinations(grid, size):
            if gcd(*(abs(cross(subset[0], x, y)) for x, y in combinations(subset[1:], 2))) == 1:
                supports.append(frozenset(subset))
    pairs = successes = 0
    for a, b in combinations_with_replacement(supports, 2):
        pairs += 1
        successes += check_pair(a, b)
    print(f"{len(supports)} full-difference-lattice supports, {pairs} unordered pairs, "
          f"{successes} incomparable pairs with interiors.")

    # Both inputs have holes and parallel boundary edges. Neither convex hull fits the other.
    a = {(0, 0), (2, 0), (8, 0), (0, 4), (8, 4),
         (1, 1), (2, 1), (1, 2), (3, 2), (5, 3)}
    b = {(0, 0), (1, 0), (4, 0), (0, 8), (4, 8),
         (1, 1), (2, 1), (1, 2), (3, 3), (2, 6)}
    assert check_pair(frozenset(a), frozenset(b))
    c = output(a, b)
    boundary_excess = sum(s * (len(z) - len(interiors(z))) for s, z in [(1, c), (-1, a), (-1, b)])
    assert boundary_excess > 0
    print(f"Sparse example: inputs {len(a)}, {len(b)}; occupied sums {len(c)}, "
          f"interior sums {len(interiors(c))}, boundary excess {boundary_excess}.")


if __name__ == "__main__":
    main()
