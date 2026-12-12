"""Paper III. Exact obstruction to simultaneous two-path lifting.

Run with Python 3. All calculations are integer or rational. The two examples
use the same 12 tetrahedra. Vertices 0 through 5 are the planar set A at z=0.
Vertices 6, 7, 8 are (-1,0), (0,-1), (0,0) at z=1. The two mixed paths are
0 -> 1 -> 2 along edge 78 and 0 -> 3 -> 4 -> 5 along edge 68. The third
path has length zero. The second example has no parallel A and triangle edges.
An extension of the second example adds site 9, makes 0 interior to conv(A)
and gives the third path positive length while preserving the contradiction.

For any hypothetical regular lifting subtract an affine function so the
heights on 0,6,7,8 are zero. The support plane of 0178 then takes value
H*x/x1 at z=0, where H=h1>0 by the strict inequality at 6. Hence
h3 > H*x3/x1 and h5 > H*x5/x1. The plane of 0368 gives h4 > h3*y4/y3.
On 4568 the plane is independent of x because 6 and 8 have equal heights,
so h1 must strictly exceed the linear interpolant of h4 and h5 at y1.
Both examples give H > 16H/15, a contradiction. This disproves the claimed
universal lifting step. Paper II proves the numerical 2/3 bound by retaining visits.
"""

from fractions import Fraction
from itertools import combinations

TETS = [tuple(map(int, word)) for word in (
    "0678 0178 1278 0368 3468 4568 0127 0346 0138 1348 1458 1258"
).split()]


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w - z*v, z*u - x*w, x*v - y*u


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def volume6(a, b, c, d):
    return abs(dot(difference(d, a), cross(difference(b, a), difference(c, a))))


def check_intersection(s, t, points):
    """A point in both tetrahedra lies in the convex hull of common vertices.

    Each weakly separating plane excludes every vertex strictly on either
    side from any convex representation of a common point. Check that these
    exclusions eliminate every nonshared vertex. Shared vertices already
    supply the reverse inclusion. A strict gap certifies disjointness.
    """
    remaining = set(s) ^ set(t)
    directions = [difference(points[i], points[j])
                  for i, j in combinations(sorted(set(s) | set(t)), 2)]
    for a, b in combinations(directions, 2):
        normal = cross(a, b)
        heights = [dot(normal, p) for p in points]
        for left, right in ((s, t), (t, s)):
            upper = max(heights[i] for i in left)
            lower = min(heights[j] for j in right)
            if upper < lower:
                assert set(s).isdisjoint(t)
                return
            if upper == lower:
                remaining = {i for i in remaining if heights[i] == upper}
                if not remaining:
                    return
    raise AssertionError(("Uncertified pair", s, t, remaining))


def hull_volume6(points):
    """Enumerate supporting planes and cone the hull facets to site 0.

    The only nonsimplicial facet is the base plane, whose cone has zero
    volume. Any facet containing 0 contributes zero for the same reason.
    """
    faces = set()
    for a, b, c in combinations(points, 3):
        normal = cross(difference(b, a), difference(c, a))
        if not any(normal):
            continue
        values = [dot(normal, difference(p, a)) for p in points]
        if min(values) >= 0 or max(values) <= 0:
            faces.add(tuple(i for i, h in enumerate(values) if h == 0))
    total = 0
    for face in faces:
        if 0 not in face:
            assert len(face) == 3
            total += volume6(points[0], *(points[i] for i in face))
    return total


def verify(vertices, expected_volume, generic=False):
    points = [(x, y, 0) for x, y in vertices] + [(-1,0,1), (0,-1,1), (0,0,1)]
    assert all(any(cross(difference(q,p), difference(r,p)))
               for p, q, r in combinations(points[:6], 3))
    if generic:
        # These projections are the three (unnormalized) outward normals.
        for normal in ((1,0), (0,1), (-1,-1)):
            assert len({dot(normal, v) for v in vertices}) == 6
    assert set().union(*TETS) == set(range(len(points)))
    volumes = [volume6(*(points[i] for i in tet)) for tet in TETS]
    assert min(volumes) > 0
    for s, t in combinations(TETS, 2):
        check_intersection(s, t, points)
    # Disjoint tetrahedron interiors, containment and full volume give coverage.
    assert sum(volumes) == hull_volume6(points) == expected_volume
    mixed = {t for t in TETS if sum(i >= 6 for i in t) == 2}
    assert mixed == {(0,1,7,8), (1,2,7,8), (0,3,6,8), (3,4,6,8), (4,5,6,8)}
    x, y = zip(*vertices)
    assert vertices[0] == (0,0)
    assert 0 < x[1] < x[2] == max(x) and 0 < y[3] < y[4] < y[1] < y[5] == max(y)
    assert min(a+b for a,b in vertices) == 0
    bound4 = Fraction(x[3], x[1]) * Fraction(y[4], y[3])
    bound5 = Fraction(x[5], x[1])
    weight = Fraction(y[1]-y[4], y[5]-y[4])
    lower_bound = (1-weight)*bound4 + weight*bound5
    assert lower_bound == Fraction(16, 15) > 1
    print("A =", vertices)
    print("66 exact pairwise intersection checks passed. Six times volume =", sum(volumes))
    print("Regularity would require H >", lower_bound, "* H for H > 0.")


def verify_interior_anchor(vertices):
    """Extend the preceding triangulation across the three visible faces."""
    points = [(x,y,0) for x,y in vertices] + [(-1,0,1), (0,-1,1), (0,0,1), (-1,-2,0)]
    base = points[:6] + [points[9]]
    assert all(any(cross(difference(q,p), difference(r,p)))
               for p, q, r in combinations(base, 3))
    for normal in ((1,0), (0,1), (-1,-1)):
        assert len({dot(normal, v) for v in base}) == 7
    # Positive barycentric witness for 0 in the triangle with vertices 2,4,9.
    assert all(6*points[2][j] + 32*points[4][j] + 140*points[9][j] == 0
               for j in (0,1))
    tets = TETS + [(0,6,7,9), (0,2,7,9), (0,4,6,9)]
    volumes = [volume6(*(points[i] for i in tet)) for tet in tets]
    assert min(volumes) > 0
    for s, t in combinations(tets, 2):
        check_intersection(s, t, points)
    assert sum(volumes) == hull_volume6(points) == 340
    print("Adding site 9 = (-1,-2) gives an interior anchor and path 0 -> 9 on 67.")
    print("105 pairwise checks passed. Six times volume = 340. Same contradiction.")


if __name__ == "__main__":
    verify([(0,0), (5,5), (9,5), (2,3), (1,4), (8,6)], 56)
    transverse = [(0,0), (10,10), (18,4), (4,6), (1,8), (16,12)]
    verify(transverse, 299, generic=True)
    verify_interior_anchor(transverse)


def verify_other_lift():
    """Seven regular cells on the first input, using different paths."""
    vertices=[(0,0),(5,5),(9,5),(2,3),(1,4),(8,6)]
    P=[(x,y,0) for x,y in vertices] + [(-1,0,1),(0,-1,1),(0,0,1)]
    heights=[2,46,105,16,21,110,0,0,0]
    def signed(I):
        a,b,c,d=(P[i] for i in I)
        return dot(difference(d,a),cross(difference(b,a),difference(c,a)))
    lower=[]
    for T in combinations(range(9),4):
        D=signed(T)
        if not D:
            continue
        residuals=[]
        for j in set(range(9))-set(T):
            value=sum(heights[i]*signed(T[:k]+(j,)+T[k+1:])
                      for k,i in enumerate(T))
            residuals.append(heights[j]-Fraction(value,D))
        if min(residuals)>=0:
            assert min(residuals)>0
            lower.append(T)
    assert set().union(*lower)==set(range(9))
    assert sum(abs(signed(T)) for T in lower)==56
    mixed=[T for T in lower if T[1]<6<=T[2]]
    assert len(mixed)==7
    print("An alternative lift of the first input has 7 mixed cells:", mixed)


if __name__=="__main__":
    verify_other_lift()


def verify_proper_pairs(vertices, interior=False):
    """Check strict lower facets for all proper pairs of the three targets."""
    points = [(x,y,0) for x,y in vertices] + [(-1,0,1),(0,-1,1),(0,0,1)]
    if interior:
        points.append((-1,-2,0))

    def orient(indices):
        a,b,c,d = (points[i] for i in indices)
        return dot(difference(d,a),cross(difference(b,a),difference(c,a)))

    first, second, third = (0,1,7,8), (0,3,6,8), (4,5,6,8)
    for pair, h, gap in [
        ((first,second), (5,8,18), Fraction(5,6)),
        ((first,third), (5,Fraction(5,2),17), Fraction(1,4)),
        ((second,third), (3,5,10), Fraction(1,2)),
    ]:
        heights = [0,10,30,*h,0,0,0] + ([30] if interior else [])
        for T in pair:
            for j in set(range(len(points))) - set(T):
                prediction = sum(heights[i]*orient(T[:k]+(j,)+T[k+1:])
                                 for k,i in enumerate(T))
                assert heights[j]-Fraction(prediction,orient(T)) >= gap
    print("Each of the three pairs has strict supporting planes.")


if __name__ == "__main__":
    verify_proper_pairs([(0,0),(5,5),(9,5),(2,3),(1,4),(8,6)])
    verify_proper_pairs(transverse)
    verify_proper_pairs(transverse,interior=True)
