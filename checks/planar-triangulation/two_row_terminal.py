"""Exact physical replay of two-row terminal interpolation, using integer points."""

from fractions import Fraction
from itertools import product
from random import Random


def determinant(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull_chain(points):
    vertices = []
    for point in points:
        while len(vertices) >= 2 and determinant(vertices[-2], vertices[-1], point) <= 0:
            vertices.pop()
        vertices.append(point)
    return vertices


def physical_counts(points):
    ordered = sorted(points)
    vertices = hull_chain(ordered)[:-1] + hull_chain(reversed(ordered))[:-1]
    if len(vertices) < 3:
        return 0, set()
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    interior = {p for p in points if all(determinant(a, b, p) > 0 for a, b in edges)}
    return len(points) + len(interior) - 2, interior


def add(a, b):
    return {(x + u, y + v) for x, y in a for u, v in b}


def widths(points):
    levels = sorted({y for x, y in points})
    return [sum(y == level for x, y in points) - 1 for level in levels]


def verify(hollow, outer):
    t, inside_h = physical_counts(hollow)
    p, q = widths(hollow)
    assert t == p + q and t > 0 and not inside_h
    t_outer, inner = physical_counts(outer)
    assert inner
    t_inner, _ = physical_counts(inner)
    interior_size = len(inner)
    outer_gain = Fraction(physical_counts(add(hollow, outer))[0] - t_outer - t, 2)
    inner_gain = Fraction(physical_counts(add(hollow, inner))[0] - t_inner - t, 2)
    residual = 2 * interior_size - 2
    a = outer_gain**2 - t * t_outer
    b = inner_gain**2 - t * t_inner
    c = outer_gain * inner_gain - t * residual
    assert min(a, b) >= 0 and (c >= 0 or c * c <= a * b)
    assert outer_gain >= inner_gain + t + 2
    if not t_inner:
        assert inner_gain >= interior_size - 1
        return t, t_outer, t_inner, interior_size, outer_gain, inner_gain

    for points, gain in ((outer, outer_gain), (inner, inner_gain)):
        row_widths = widths(points)
        s = len(row_widths) - 1
        assert all(gain >= u + j * p + (s - j) * q for j, u in enumerate(row_widths))

    n = len(widths(inner)) - 1
    r = len(widths(outer)) - 1
    assert r >= n + 2
    if t >= 2:
        w = Fraction(t, 2)
        effective = n + 2
        big_width = outer_gain - w * effective
        small_width = inner_gain - w * n
        assert t_outer <= 2 * effective * big_width
        assert t_inner <= 2 * n * small_width
        assert residual <= effective * small_width + n * big_width
    else:
        assert 2 * interior_size <= (inner_gain + 1) * (inner_gain + 2)
        assert residual <= outer_gain * inner_gain
    return t, t_outer, t_inner, interior_size, outer_gain, inner_gain


def examples():
    triangle = {(0, 0), (1, 0), (0, 1)}
    rectangle = set(product(range(4), range(2)))
    broken = {(0, 0), (2, 0), (5, 0), (-1, 3), (4, 3)}
    base = {(0, 0), (6, 0), (5, 6), (0, 6)}
    interior_sites = list(product(range(1, 4), range(1, 4)))
    for mask in range(1, 2**len(interior_sites)):
        outer = base | {p for j, p in enumerate(interior_sites) if (mask >> j) & 1}
        for h in (triangle, rectangle, broken):
            yield h, outer

    # The outer support can have many occupied rows entirely removed by peeling.
    tall = {(0, 0), (0, 31), (13, 31), (13, 0)}
    tall |= {(0, y) for y in range(1, 31)}
    tall |= {p for p in product((2, 6, 10), (2, 3, 28))}
    yield triangle, tall
    yield broken, tall

    rng = Random(20261203)
    for _ in range(130):
        grid = list(product(range(7), range(7)))
        size = rng.randint(9, 40)
        outer = set(rng.sample(grid, size)) | {(0, 0), (0, 6), (6, 0), (6, 6), (3, 3)}
        hollow = {
            (x, y) for x, y in product(range(9), (0, 4)) if rng.randrange(3) != 0
        } | {(0, 0), (1, 0), (3, 4)}
        yield hollow, outer


def main():
    h = set(product(range(4), range(2)))
    outer = set(product(range(7), range(4)))
    values = verify(h, outer)
    assert values == (6, 36, 8, 10, 15, 7)
    t, big, small, sites, v0, v1 = values
    f = Fraction(3, 4)
    u = 1 - f
    assert v0 * v1 < t * (2 * sites - 2)
    assert (u * v0 + f * v1) ** 2 == t * (
        u * u * big + 2 * u * f * (2 * sites - 2) + f * f * small
    )
    count = 1
    for hollow, companion in examples():
        verify(hollow, companion)
        count += 1
    print(f"Verified {count} physical configurations and interior-parameter equality at f=3/4.")


if __name__ == "__main__":
    main()
