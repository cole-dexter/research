"""Exact examples for triangles-common-rays.md. Run with python3 -I on this file."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def turn(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


def hull(points):
    points = sorted(set(points))

    def chain(order):
        result = []
        for p in order:
            while len(result) >= 2 and turn(result[-2], result[-1], p) <= 0:
                result.pop()
            result.append(p)
        return result[:-1]

    return chain(points) + chain(reversed(points))


def edges(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def add(left, right):
    return {(x + z, y + w) for x, y in left for z, w in right}


def sites(vertices, index=1, unit=0):
    """Fill the polygon using y ≡ unit*x mod index in integer numerators."""
    xs, ys = zip(*vertices)
    sides = list(edges(vertices))
    return {(x, y) for x in range(min(xs), max(xs) + 1)
            for y in range(min(ys) + (unit*x - min(ys)) % index, max(ys) + 1, index)
            if all(turn(p, q, (x, y)) >= 0 for p, q in sides)}


def triangle_count(points, vertices):
    sides = list(edges(vertices))
    interior = sum(all(turn(p, q, z) > 0 for p, q in sides) for z in points)
    return len(points) + interior - 2


@lru_cache(None)
def triangle(a, b, index, unit):
    return frozenset((x, y) for x in range(index*a + 1)
                     for y in range(unit*x % index, index*b + 1, index)
                     if b*x + a*y <= index*a*b)


def triangle_test(a, b, c, d, index, unit):
    p = [(0, 0), (index*a, 0), (0, index*b)]
    q = [(0, 0), (index*c, 0), (0, index*d)]
    left, right = triangle(a, b, index, unit), triangle(c, d, index, unit)
    actual = add(left, right)
    polygon = hull(add(p, q))
    holes = sites(polygon, index, unit) - actual
    t = triangle_count(actual, polygon)
    delta = abs(a*d - b*c)
    assert triangle_count(left, p) == index*a*b
    assert triangle_count(right, q) == index*c*d
    assert t == index*(a*b + c*d + 2*max(a*d, b*c)) - 2*len(holes)
    target = index*(a+c)*(b+d)
    assert t == target if delta == 0 else t > target
    counts = Counter((x % index, y % index) for x, y in holes)
    assert counts[0, 0] == 0
    if (a-c)*(b-d) < 0:
        for i in range(1, index):
            j = unit*i % index
            assert counts[i, j] + counts[-i % index, -j % index] <= delta
    return t, holes


def check_triangles():
    cases = Counter()
    for index in range(1, 8):
        for unit in range(index):
            if gcd(unit, index) != 1:
                continue
            for a, b, c, d in product(range(1, 4), repeat=4):
                t, holes = triangle_test(a, b, c, d, index, unit)
                assert t > 0
                order = (a-c)*(b-d)
                kind = "equal intercept" if order == 0 else "nested" if order > 0 else "crossed"
                cases[kind] += 1
                cases["with holes"] += bool(holes)
                cases["with order-two hole"] += any(
                    (x % index or y % index) and (2*x) % index == (2*y) % index == 0
                    for x, y in holes)
    assert all(cases[key] for key in ("nested", "crossed", "equal intercept", "with order-two hole"))
    print("Small triangle pairs:", dict(cases))
    for intercepts, missing, expected_tau in [((3, 4, 2, 1), (3, 7), 58),
                                              ((2, 1, 1, 2), (3, 3), 22)]:
        t, holes = triangle_test(*intercepts, 2, 1)
        assert t == expected_tau and holes == {missing}
        a, b, c, d = intercepts
        assert (b+d)*missing[0] + (a+c)*missing[1] == 2*(a+c)*(b+d)
        print(f"Index-two intercepts {intercepts}: missing doubled coordinate {missing}, tau={t}")


def scaled(ray, length):
    return (length*ray[0], length*ray[1])


def radial_form(rays, lengths):
    return sum(det(rays[i-1], rays[i]) * lengths[i-1] * lengths[i]
               for i in range(len(rays)))


def strictly_above(u, v, result):
    return result > u+v and (result-u-v)**2 > 4*u*v


def check_radial(rays, a, b):
    polygons = [[scaled(ray, n) for ray, n in zip(rays, radii)] for radii in (a, b)]
    for p in polygons:
        assert all(det(z, w) > 0 for z, w in edges(p))
        assert len(hull(p)) == len(rays)
    left, right = map(sites, polygons)
    p, q = polygons
    actual = add(left, right)
    polygon = hull(add(p, q))
    u, v = triangle_count(left, p), triangle_count(right, q)
    f = radial_form(rays, [x+y for x, y in zip(a, b)])
    t = triangle_count(actual, polygon)
    assert (u, v) == (radial_form(rays, a), radial_form(rays, b))
    local_tau = 0
    for i in range(len(rays)):
        origin = (0, 0)
        lp = [origin, p[i-1], p[i]]
        lq = [origin, q[i-1], q[i]]
        local = add(sites(lp), sites(lq))
        local_tau += triangle_count(local, hull(add(lp, lq)))
    assert t >= local_tau >= f
    if len(rays) == 5:
        assert (u, v, f, t) == (24, 26, 98, 106)
        assert f > u+v and (f-u-v)**2 < 4*u*v
    else:
        assert strictly_above(u, v, f)
    assert strictly_above(u, v, t)
    print(f"{len(rays)} rays: inputs {u},{v}, radial {f}, local {local_tau}, actual {t}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_triangles()
    check_radial([(1, 0), (0, 1), (-1, -1)], [2, 3, 4], [7, 10, 5])
    check_radial([(1, 0), (1, 2), (-1, 0), (0, -1)], [4, 4, 4, 4], [3, 4, 2, 3])
    check_radial([(1, 0), (1, 1), (-1, 1), (-1, 0), (0, -1)], [2]*5, [1, 3, 3, 1, 1])
