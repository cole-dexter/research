"""Check the seven-site certificate in Paper II, using Python 3's standard library.

Run "python3 seven-points.py" from this file's directory. The labels follow
the notation of the seven-site example.
The labels below use O for a_* and b0,b1,b2 for the top vertices.
All determinants and all simplex intersection tests are exact.
"""

from fractions import Fraction
from itertools import combinations


POINTS = {
    "O": (0, 0, 0),
    "w0": (-2, -9, 0),
    "w1": (8, 3, 0),
    "w2": (-7, 6, 0),
    "b0": (3, 0, 1),
    "b1": (-2, 2, 1),
    "b2": (-1, -3, 1),
}


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def diff(x, y):
    return tuple(a - b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return (b * f - c * e, c * d - a * f, a * e - b * d)


def det(x, y, z):
    return dot(cross(x, y), z)


def volume6(vertices):
    p, q, r, s = (POINTS[v] for v in vertices)
    return det(diff(q, p), diff(r, p), diff(s, p))


def hull_volume6():
    # The origin is interior to the base. Each facet of the six outer
    # vertices is a triangle. Cone each supporting triangle to the origin.
    outer = set(POINTS) - {"O"}
    total = 0
    for face in combinations(sorted(outer), 3):
        sides = [volume6((*face, v)) for v in outer.difference(face)]
        if min(sides) >= 0 or max(sides) <= 0:
            assert 0 not in sides
            total += abs(volume6(("O", *face)))
    return total


def halfspaces(tet):
    # n·x <= c, with the omitted vertex on the interior side.
    for face in combinations(tet, 3):
        p, q, r = (POINTS[v] for v in face)
        normal = cross(diff(q, p), diff(r, p))
        if any(dot(normal, diff(POINTS[v], p)) > 0 for v in tet):
            normal = tuple(-z for z in normal)
        yield normal, dot(normal, p)


def intersection_vertices(tet1, tet2):
    # Every extreme point of a bounded intersection in R^3 lies on at
    # least three linearly independent active planes. Use Cramer's rule.
    inequalities = [*halfspaces(tet1), *halfspaces(tet2)]
    vertices = set()
    for planes in combinations(inequalities, 3):
        rows, constants = zip(*planes)
        denominator = det(*rows)
        if not denominator:
            continue
        x, y, z = zip(*rows)
        numerators = (det(constants, y, z), det(x, constants, z), det(x, y, constants))
        point = tuple(Fraction(value, denominator) for value in numerators)
        if all(dot(n, point) <= c for n, c in inequalities):
            vertices.add(point)
    return vertices


def check_triangulation(tets):
    volumes = [abs(volume6(tet)) for tet in tets]
    assert min(volumes) > 0 and sum(volumes) == hull_volume6()
    assert set().union(*tets) == set(POINTS)
    for t1, t2 in combinations(tets, 2):
        expected = {POINTS[v] for v in set(t1).intersection(t2)}
        if intersection_vertices(t1, t2) != expected:
            return False
    return True


def proposed_tets(colors):
    yield ("O", "b0", "b1", "b2")
    for k, color in enumerate(colors):
        yield ("O", f"w{k}", f"w{(k + 2) % 3}", color)
    for radial in (True, False):
        for k in range(3):
            end = "O" if radial else f"w{(k + 2) % 3}"
            yield (end, f"w{k}", f"b{(k + 1) % 3}", f"b{(k + 2) % 3}")


def regular_tets(heights):
    # The order is exactly (a_*, w_0, w_2, w_1), in both examples.
    w = dict(zip(("O", "w0", "w2", "w1"), heights))
    w.update(b0=0, b1=0, b2=0)
    for tet in combinations(POINTS, 4):
        denominator = volume6(tet)
        if not denominator:
            continue
        residuals = []
        for v in set(POINTS).difference(tet):
            # Interpolate the lifting on this tetrahedron at v via
            # signed volume ratios, i.e. barycentric coordinates.
            numer = sum(w[name] * volume6((*tet[:i], v, *tet[i+1:]))
                        for i, name in enumerate(tet))
            residuals.append(w[v] - Fraction(numer, denominator))
        if min(residuals) >= 0:
            assert min(residuals) > 0, "Nonsimplicial lower face"
            yield tet


if __name__ == "__main__":
    print("Six times the Cayley hull volume:", hull_volume6())
    proposed = list(proposed_tets(("b1", "b2", "b0")))
    assert check_triangulation(proposed)
    assert sum(sum(POINTS[v][2] for v in t) == 2 for t in proposed) == 6
    lower = list(regular_tets((0, 1, 2, 4)))
    assert check_triangulation(lower)
    assert sum(sum(POINTS[v][2] for v in t) == 2 for t in lower) == 5
    print("Verified a six-cell mixed count and a regular lift with five mixed cells.")
