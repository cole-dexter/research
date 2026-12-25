"""Exact n=2 checks for papers/stereographic-hulls.md with rational inputs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))


def facets(points):
    """Supporting triples of a full-dimensional simplicial polyhedron."""
    for tri in combinations(points, 3):
        a, b, c = tri
        normal = cross(sub(b, a), sub(c, a))
        values = [dot(normal, sub(p, a)) for p in points]
        if min(values) >= 0 or max(values) <= 0:
            if values.count(0) != 3:
                raise ValueError("This example routine assumes triangular facets")
            yield tri


def formula(triangles, s):
    terms = []
    for tri in triangles:
        a, b, c = (sub(p, s) for p in tri)
        terms.append(abs(dot(cross(a, b), c)) / prod(1 - dot(s, p) for p in tri))
    return sum(terms), terms.count(0)


def hull_area(points, s):
    # Householder reflection sends the pole to the north pole.
    u = sub(s, (0, 0, 1))

    def planar(p):
        a = 2 * dot(p, u) / dot(u, u) if dot(u, u) else 0
        return tuple(2 * (p[j] - a * u[j]) / (1 - dot(s, p)) for j in range(2))

    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    def chain(seq):
        out = []
        for p in seq:
            while len(out) > 1 and det(sub(out[-1], out[-2]), sub(p, out[-2])) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]

    xy = sorted(map(planar, points))
    boundary = chain(xy) + chain(reversed(xy))
    return sum(det(v, boundary[(j + 1) % len(boundary)])
               for j, v in enumerate(boundary)) / 2


def sphere(a, b):
    d = 1 + a*a + b*b
    return F(2*a, d), F(2*b, d), F(d-2, d)


if __name__ == "__main__":
    axes = [tuple(map(F, p)) for p in product((-1, 0, 1), repeat=3) if dot(p, p) == 1]
    tetra = axes[:3] + [sphere(1, 1)]
    candidates = [sphere(a, b) for a, b in product(range(-6, 7), repeat=2)]
    candidates += [(F(0), F(0), F(1))]
    for sites in [axes, tetra]:
        faces = list(facets(sites))
        total = wall = 0
        for pole in candidates:
            if pole in sites:
                continue
            value, zeros = formula(faces, pole)
            if value != hull_area(sites, pole):
                raise ArithmeticError(pole)
            total += 1
            wall += int(zeros > 0)
        print(f"{len(sites)} sites, {len(faces)} facets, {total} exact matches, {wall} on facet planes")
