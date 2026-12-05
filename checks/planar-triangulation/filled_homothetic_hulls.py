"""Exact finite checks for filled-homothetic-hulls.md. Run with python3 -I."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

# Use the repository's exact lattice polygon operations even in isolated mode.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_ray_triangles import add, det, edges, hull, sites, triangle_count, turn


def scale(poly, degree):
    return [(degree*x, degree*y) for x, y in poly]


def interior(z, poly):
    return all(turn(a, b, z) > 0 for a, b in edges(poly))


def barycentric(tri, z, degree):
    a, b, c = tri
    delta = (z[0] - degree*a[0], z[1] - degree*a[1])
    den = turn(a, b, c)
    second = Fraction(det(delta, (c[0]-a[0], c[1]-a[1])), den)
    third = Fraction(det((b[0]-a[0], b[1]-a[1]), delta), den)
    return degree - second - third, second, third


def assigned_site(tri, z, k, ell):
    coords = barycentric(tri, z, k+ell)
    floors = [v // 1 for v in coords]
    frac = [v - floor for v, floor in zip(coords, floors)]
    degree = sum(frac)
    p = [ell-1-n for n in floors]
    assert min(p) >= 0 and degree in (0, 1, 2)
    g = k - ell
    if degree == 0:
        t = [g+1, 1, 1]
    elif degree == 1:
        t = [0, 0, 0]
        t[frac.index(0) if 0 in frac else 0] = g+1
    else:
        t = [g-1, 0, 0]
    beta = [frac[i] + p[(i+1) % 3] + t[i] for i in range(3)]
    assert sum(beta) == ell and all(0 < b <= a for a, b in zip(coords, beta))
    image = tuple(sum(beta[i]*tri[i][j] for i in range(3)) for j in (0, 1))
    assert all(c.denominator == 1 for c in image)
    return tuple(map(int, image))


def check_slots(poly, k, ell, counts):
    used = set()
    for i in range(1, len(poly)-1):
        tri = [poly[0], poly[i], poly[i+1]]
        large = sites(scale(tri, k))
        corner_sums = add(large, scale(tri, ell))
        small = scale(tri, ell)
        for z in sites(scale(tri, k+ell)) - corner_sums:
            # Alternate vertex orders to exercise both signs of the determinant.
            order = tri if (k+ell+i) % 2 else tri[::-1]
            image = assigned_site(order, z, k, ell)
            assert interior(image, small) and image not in used
            assert (z[0]-image[0], z[1]-image[1]) in large
            used.add(image)
        counts["triangles"] += 1
    counts["injected sites"] += len(used)


def companions(poly, full):
    vertices = set(poly)
    yield full
    yield vertices
    yield vertices | {z for z in full if interior(z, poly)}
    yield {z for z in full if not interior(z, poly)}
    for mod in (2, 3, 5, 11):
        yield vertices | {(x, y) for x, y in full if (5*x+7*y) % mod == 1}


def check_reflected(large, small, corners, k, ell, volume, left, right, losses):
    reflected = add(large, scale(small, -1))
    poly = hull(add(scale(corners, k), scale(corners, -ell)))
    actual = triangle_count(reflected, poly)
    baseline = (k*k + 4*k*ell + ell*ell)*volume
    missing_i, missing_e = losses
    assert baseline - actual <= 6*missing_i + missing_e
    # actual >= (sqrt(left)+sqrt(right))^2 + 3*k*ell*volume/2.
    difference = 2*(actual-left-right) - 3*k*ell*volume
    assert difference >= 0 and difference*difference >= 16*left*right


def main():
    polygons = [
        [(1, -2), (0, -1), (-2, -1), (-2, -2)],
        [(0, 0), (3, 0), (2, 2), (0, 1)],
        [(1, -1), (4, 1), (1, 3)],
        [(0, 0), (2, 2), (1, 4), (-2, 3), (-2, 0)],
        [(0, 0), (1, 0), (2, 7)],
        [(0, 0), (5, 0), (1, 1), (0, 1)],
    ]
    counts = Counter()
    for vertices in polygons:
        poly = hull(vertices)
        assert len(poly) == len(vertices)
        volume = sum(det(a, b) for a, b in edges(poly))
        difference_body = hull(add(poly, scale(poly, -1)))
        difference_volume = sum(det(a, b) for a, b in edges(difference_body))
        mu = Fraction(difference_volume - 2 * volume, 2 * volume)
        if (5, 0) in poly:
            assert volume == 6 and difference_volume == 32 and mu == Fraction(5, 3)
        for ell in range(1, 5):
            small_poly = scale(poly, ell)
            full = sites(small_poly)
            for k in range(ell, 6):
                large = sites(scale(poly, k))
                signed_full = sites(hull(add(scale(poly, k), scale(poly, -ell))))
                corner_diffs = (add(large, scale(poly, -ell))
                                | add(scale(poly, k), scale(full, -1)))
                assert signed_full == corner_diffs
                out_poly = scale(poly, k+ell)
                out_full = sites(out_poly)
                if k > ell:
                    check_slots(poly, k, ell, counts)
                else:
                    assert add(large, full) == out_full
                for small in set(map(frozenset, companions(small_poly, full))):
                    actual_set = add(large, small)
                    holes = out_full - actual_set
                    missing = full - small
                    missing_i = sum(interior(z, small_poly) for z in missing)
                    missing_e = len(missing) - missing_i
                    right = triangle_count(small, small_poly)
                    left = k*k*volume
                    assert ell*ell*volume-right == 2*missing_i+missing_e
                    if k > ell:
                        assert all(interior(z, out_poly) for z in holes)
                        assert len(holes) <= missing_i
                        counts["positive cases"] += 1
                        counts["actual holes"] += len(holes)
                    actual = triangle_count(actual_set, out_poly)
                    threshold = actual - left - right
                    assert threshold > 0 and threshold*threshold >= 4*left*right
                    assert (threshold*threshold == 4*left*right) == (not missing)
                    signed_actual = add(large, scale(small, -1))
                    signed_poly = hull(signed_full)
                    signed_count = triangle_count(signed_actual, signed_poly)
                    signed_defect = triangle_count(signed_full, signed_poly) - signed_count
                    assert signed_defect <= len(poly) * (2 * missing_i + missing_e)
                    x = Fraction(k, ell)
                    n = len(poly) - 1
                    if x >= n or 2 * n * mu * x >= n * n + x * x:
                        mixed_gain = signed_count - left - right
                        assert mixed_gain >= 0 and mixed_gain**2 >= 4 * left * right
                        counts["shape criterion cases"] += 1
                    if len(poly) == 3:
                        check_reflected(large, small, poly, k, ell, volume, left,
                                        right, (missing_i, missing_e))
                        counts["reflected cases"] += 1
    assert counts["actual holes"] > 0 and counts["injected sites"] > 0
    print(", ".join(f"{key}: {counts[key]}" for key in sorted(counts)))


if __name__ == "__main__":
    main()
