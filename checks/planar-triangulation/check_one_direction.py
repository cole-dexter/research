"""Replay the one-direction triangulation bound on two small integer grids.

Cole Dexter and GPT 6.2 Astra, December 2026. Run with Python 3.
"""

from itertools import combinations, product


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def convex_hull(points):
    """Return the extreme vertices counterclockwise; collinear edge sites are omitted."""
    def half(sequence):
        chain = []
        for point in sequence:
            while len(chain) > 1 and cross(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        return chain

    ordered = sorted(points)
    return half(ordered)[:-1] + half(reversed(ordered))[:-1]


def profile(points):
    hull = convex_hull(points)
    if len(hull) < 3:
        return None
    edges = list(zip(hull, hull[1:] + hull[:1]))
    interior = sum(all(cross(p, q, x) > 0 for p, q in edges) for x in points)
    return len(points), interior, len(points) + interior - 2


def admissible_subsets(grid):
    for size in range(3, len(grid) + 1):
        for points in combinations(grid, size):
            data = profile(points)
            if data is not None:
                yield points, data


def check_pair(left, right, left_profile, right_profile):
    cells = {}
    for (x, y), (u, v) in product(left, right):
        cells.setdefault((y, v), set()).add((x + u, y + v))

    sumset = set.union(*cells.values())
    overlap = sum(map(len, cells.values())) - len(sumset)
    n, i, left_triangles = left_profile
    m, j, right_triangles = right_profile
    size, interior, triangles = profile(sumset)
    r = len({y for _, y in left})
    s = len({y for _, y in right})

    assert size + overlap >= s*n + r*m - r*s
    assert interior + overlap >= max(s*i, r*j)
    assert triangles + 2 + 2*overlap >= max(s*(n + i), r*(m + j))
    excess = triangles - 2*left_triangles - 2*right_triangles
    assert excess >= 3 - 2*overlap
    return overlap, excess


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    left_sets = list(admissible_subsets(list(product(range(3), (0, 1)))))
    right_sets = list(admissible_subsets(list(product(range(3), (0, 1, 3)))))
    zero_overlap = 0
    minimum = None
    for left, left_profile in left_sets:
        for right, right_profile in right_sets:
            overlap, excess = check_pair(left, right, left_profile, right_profile)
            if overlap == 0:
                zero_overlap += 1
                if minimum is None or excess < minimum[0]:
                    minimum = (excess, left, right)

    total = len(left_sets) * len(right_sets)
    assert (total, zero_overlap, minimum[0]) == (18400, 4850, 3)
    print(f"Checked {total} ordered pairs, including {zero_overlap} with zero overlap.")
    print(f"Minimum excess with zero overlap is {minimum[0]}.")
    print(f"Attaining pair: {minimum[1]} and {minimum[2]}.")


if __name__ == "__main__":
    main()
