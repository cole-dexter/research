"""Exact finite checks of the saturated-polygon inverse-cardinality formula."""
from fractions import Fraction
from math import gcd


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def signed_distance(a, b, x):
    return determinant((b[0] - a[0], b[1] - a[1]), (x[0] - a[0], x[1] - a[1]))


def sites(polygon, k):
    hull = [(k*x, k*y) for x, y in polygon]
    xs, ys = zip(*hull)
    points, boundary = set(), set()
    for i in range(min(xs), max(xs) + 1):
        for j in range(min(ys), max(ys) + 1):
            signs = [signed_distance(a, b, (i, j)) for a, b in edges(hull)]
            if min(signs) >= 0:
                points.add((i, j))
                if min(signs) == 0:
                    boundary.add((i, j))
    return points, boundary


def check(polygon, last):
    h = sum(determinant(a, b) for a, b in edges(polygon))
    b = sum(gcd(abs(y[0] - x[0]), abs(y[1] - x[1])) for x, y in edges(polygon))
    assert h > 0 and all(signed_distance(x, y, z) >= 0
                         for x, y in edges(polygon) for z in polygon)
    B, bd = sites(polygon, 1)
    assert b == len(bd)
    tb = 2*len(B) - b - 2
    for k in range(1, last+1):
        A, ab = sites(polygon, k)
        C, cb = sites(polygon, k+1)
        assert {(x+u, y+v) for x, y in A for u, v in B} == C
        n, g = len(A), len(C)-len(A)
        f = 1 + Fraction(g*(g-h), 2*h)
        correction = Fraction(h*h-b*b, 8*h)
        assert n == f + correction
        assert (2*n, 2*g) == (h*k*k+b*k+2, 2*h*k+h+b)
        ta, tc = 2*n - len(ab) - 2, 2*len(C) - len(cb) - 2
        assert (ta, tb, tc) == (h*k*k, h, h*(k+1)**2)
        assert tc - ta - tb >= 0 and (tc-ta-tb)**2 == 4*ta*tb
        if polygon == [(0,0),(1,0),(2,5)] and k == 1:
            assert B == {(0,0),(1,0),(2,5),(1,1),(1,2)}
            print(f'determinant five: n={n}, |A+B|={len(C)}, g={g}, '
                  f'F={f}, correction={correction}, triangles={(ta,tb,tc)}')
    return last


if __name__ == '__main__':
    polygons = [
        [(0,0),(1,0),(2,5)], [(0,0),(1,0),(0,1)],
        [(0,0),(2,0),(2,2),(0,2)], [(-2,-1),(2,-1),(3,1),(0,3),(-2,1)],
        [(0,0),(1,0),(2,7)], [(0,0),(1,0),(2,9)]
    ]
    total = sum(check(polygon, 12) for polygon in polygons)
    print(f'All {total} set-level checks passed using integer coordinates and rational arithmetic.')
