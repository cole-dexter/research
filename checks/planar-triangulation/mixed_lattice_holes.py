"""Exact checks for filled polygons under two independent dilations."""

from functools import lru_cache
from itertools import combinations, product
from math import comb


def cross(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


def hull(points):
    points = sorted(set(points))

    def chain(order):
        result = []
        for p in order:
            while len(result) >= 2 and cross(result[-2], result[-1], p) <= 0:
                result.pop()
            result.append(p)
        return result[:-1]

    return tuple(chain(points) + chain(reversed(points)))


@lru_cache(None)
def sites(vertices):
    xs, ys = zip(*vertices)
    edges = tuple(zip(vertices, vertices[1:] + vertices[:1]))
    return frozenset((x, y)
                     for x in range(min(xs), max(xs) + 1)
                     for y in range(min(ys), max(ys) + 1)
                     if all(cross(a, b, (x, y)) >= 0 for a, b in edges))


def sums(left, right):
    return {(x + u, y + v) for x, y in left for u, v in right}


def dilate(vertices, scale):
    return tuple((scale*x, scale*y) for x, y in vertices)


def missing(p, q, k, l):
    p, q = dilate(p, k), dilate(q, l)
    return sites(hull(sums(p, q))) - sums(sites(p), sites(q))


def check_monotonicity(p, q, bound):
    counts = {(k, l): len(missing(p, q, k, l))
              for k, l in product(range(1, bound + 1), repeat=2)}
    for (k, l), h in counts.items():
        if k < bound:
            assert k * counts[k+1, l] <= (k+1) * h
        if l < bound:
            assert l * counts[k, l+1] <= (l+1) * h


def doubled_area(vertices):
    return sum(x*v - y*u for (x, y), (u, v)
               in zip(vertices, vertices[1:] + vertices[:1]))


def check_trapezoids():
    shapes = [hull([(0, 0), (b, 0), (x+c, h), (x, h)])
              for h, b, c, x in product([2, 3], [1, 2], [1, 2], [-4, 1, 7])]
    # Both slope alternatives occur, including pairs with a strict sum deficit.
    holes_seen = False
    for p, q in combinations(shapes, 2):
        r, s = max(y for _, y in p), max(y for _, y in q)
        combined = hull(sums(p, q))
        holes = len(missing(p, q, 1, 1))
        holes_seen |= holes > 0
        count = doubled_area(combined) - 2*holes
        vp, vq = doubled_area(p), doubled_area(q)
        surplus = r*s*count - (r+s)*(s*vp + r*vq)
        assert surplus >= 0

        def wall_displacements(poly, height):
            bottom = sorted(x for x, y in poly if y == 0)
            top = sorted(x for x, y in poly if y == height)
            return (top[0]-bottom[0], top[-1]-bottom[-1])

        a, b = wall_displacements(p, r), wall_displacements(q, s)
        assert (surplus == 0) == all(s*x == r*y for x, y in zip(a, b))
    assert holes_seen


def check_persistent_family(m):
    p = ((0, 0), (1, 0), (1, 1))
    q = ((0, 0), (1, m), (1, m+1))
    stable = {(h, y) for h in range(1, m-1) for j in range(h)
              for y in range(m*j+h+1, m*(j+1))}
    assert len(stable) == comb(m, 3)
    for k, l in product(range(1, m), repeat=2):
        observed = missing(p, q, k, l)
        predicted = {(h, y) for h in range(k+l+1)
                     for j in range(max(0, h-k), min(l, h))
                     for y in range(m*j+h+1, m*(j+1))}
        assert predicted == observed
        if min(k, l) >= m-2:
            assert observed == stable


if __name__ == "__main__":
    examples = [hull(points) for points in (
        [(0, 0), (3, 1), (1, 2)],
        [(0, 0), (1, 0), (2, 1)],
        [(0, 0), (2, 3), (1, 2)],
        [(-1, 2), (0, 0), (2, 1), (2, 3)],
        [(0, 0), (2, 0), (2, 1), (0, 1)],
        [(0, 0), (1, 4), (1, 6), (0, 1)],
        [(0, 0), (1, 5), (2, 12)],
    )]
    for p, q in combinations(examples, 2):
        check_monotonicity(p, q, 5)
    check_trapezoids()
    for m in range(3, 10):
        check_persistent_family(m)
    print("21 pairs at 25 bidegrees each, 276 trapezoid pairs, and 7 exact persistent-hole families passed.")
