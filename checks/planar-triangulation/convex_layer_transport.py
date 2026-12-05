"""Exact physical examples for convex-layer transport, using the standard library."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def half_hull(ordered):
    vertices = []
    for point in ordered:
        while len(vertices) >= 2 and turn(vertices[-2], vertices[-1], point) <= 0:
            vertices.pop()
        vertices.append(point)
    return vertices[:-1]


@dataclass
class Layer:
    sites: frozenset
    interior: frozenset
    boundary: int
    triangles: int
    dimension: int


def measure(sites):
    sites = frozenset(sites)
    ordered = sorted(sites)
    assert ordered
    hull = half_hull(ordered) + half_hull(reversed(ordered))
    if len(hull) < 3:
        dim = int(len(sites) > 1)
        return Layer(sites, frozenset(), 2 * (len(sites) - 1), 0, dim)
    edges = list(zip(hull, hull[1:] + hull[:1]))
    inside = frozenset(p for p in sites if all(turn(a, b, p) > 0 for a, b in edges))
    boundary = len(sites) - len(inside)
    return Layer(sites, inside, boundary, 2 * len(inside) + boundary - 2, 2)


def peel(sites):
    layers = [measure(sites)]
    while layers[-1].interior:
        layers.append(measure(layers[-1].interior))
    return layers


def sum_measure(a, b):
    return measure((x + u, y + v) for x, y in a.sites for u, v in b.sites)


def twice_mixed(a, b, total):
    return total.triangles - a.triangles - b.triangles


def check_step(a, child, b, total, child_total):
    assert a.interior == child.sites
    assert child_total.sites <= total.interior
    omitted = len(total.interior) - len(child_total.sites)
    outer_excess = total.boundary - a.boundary - b.boundary
    inner_excess = child_total.boundary - child.boundary - b.boundary
    assert min(outer_excess, inner_excess) >= 0
    assert a.triangles - child.triangles == a.boundary + child.boundary
    drop = twice_mixed(a, b, total) - twice_mixed(child, b, child_total)
    assert drop == 2 * (b.boundary + omitted) + outer_excess + inner_excess
    # Residual area in a partial layer, checked at an interior fraction as well.
    for f in (Fraction(0), Fraction(2, 5), Fraction(1)):
        left = 1 - f
        integrated = a.triangles - 2 * a.boundary * f - (child.boundary - a.boundary) * f**2
        bernstein = left**2 * a.triangles + f**2 * child.triangles
        bernstein += 2 * left * f * (2 * len(child.sites) - 2)
        assert integrated == bernstein


def check_grid(A, B):
    sums = [[sum_measure(a, b) for b in B] for a in A]
    dp = [[0 for b in B] for a in A]
    base = twice_mixed(A[0], B[0], sums[0][0])
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            current = sums[i][j]
            assert current.boundary >= a.boundary + b.boundary
            # Largest sum of edge lower bounds along a monotone integer path.
            candidates = [0]
            if i:
                check_step(A[i - 1], a, b, sums[i - 1][j], current)
                candidates.append(dp[i - 1][j] + b.boundary)
            if j:
                check_step(B[j - 1], b, a, sums[i][j - 1], current)
                candidates.append(dp[i][j - 1] + a.boundary)
            dp[i][j] = max(candidates)
            drop = base - twice_mixed(a, b, current)
            removed = (A[0].triangles - a.triangles) * (B[0].triangles - b.triangles)
            assert drop >= 2 * dp[i][j] and dp[i][j]**2 >= removed
            if a.dimension < 2 and b.dimension < 2:
                assert base >= 0 and base**2 >= 4 * A[0].triangles * B[0].triangles
    return len(A) * len(B)


def fixtures():
    # Centered shells here retain a single point. The second shell system
    # has a three-point terminal segment with missing internal lattice sites.
    diamond = {(0, 0)}
    nested_rectangles = {(-4, 0), (0, 0), (4, 0)}
    for r in (2, 5, 8):
        diamond.update(((r, 0), (-r, 0), (0, r), (0, -r)))
    for r in (1, 2, 3):
        nested_rectangles.update(product((-5 - r, 5 + r), (-r, r)))
    assert [a.dimension for a in peel(diamond)] == [2, 2, 2, 0]
    assert [a.dimension for a in peel(nested_rectangles)] == [2, 2, 2, 1]
    # Mixed terminal dimensions, an asymmetric terminal segment, and a
    # planar core with triangle count > 0 at the last nonempty layer.
    asymmetric = {(0, 0), (0, 10), (13, 0), (2, 2), (3, 3), (5, 5)}
    hollow_core = {(-7, -5), (9, -5), (0, 10), (-1, -1), (1, 0), (0, 1)}
    assert peel(asymmetric)[-1].dimension == 1
    assert peel(hollow_core)[-1].dimension == 2
    line = {(0, 0), (1, 0), (4, 0)}
    cross = {(3, 4), (3, 6), (3, 11)}
    plane_grid = sum_measure(measure(line), measure(cross))
    assert (plane_grid.boundary, len(plane_grid.interior), plane_grid.triangles) == (8, 1, 8)
    parallel = sum_measure(measure(line), measure({(0, 2), (3, 2)}))
    assert parallel.dimension == 1 and parallel.boundary == 8
    samples = [diamond, nested_rectangles, asymmetric, hollow_core, line, cross, {(3, 1)}]
    samples += [set(product(range(5), range(5))), set(product(range(6), range(4)))]
    # Deterministic sparse/dense sets. The four corners are always retained.
    rng = Random(89231)
    square = list(product(range(6), repeat=2))
    for k in range(16):
        samples.append(set(rng.sample(square, 7 + k)) | {(0, 0), (0, 5), (5, 0), (5, 5)})
    return list(map(peel, samples))


if __name__ == "__main__":
    examples = fixtures()
    grids = list(combinations_with_replacement(examples, 2))
    cuts = sum(check_grid(a, b) for a, b in grids)
    print(f"Verified {len(grids)} layer grids and {cuts} physical cuts.")
