"""Exact checks for homothetic-boundary-mesh.md. Run with python3 -I."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_ray_triangles import add, edges, hull, sites, triangle_count, turn
from filled_homothetic_hulls import interior, scale


def require(condition):
    if not condition:
        raise ValueError("geometric check failed")


def edge_list(p, q):
    dx, dy = q[0]-p[0], q[1]-p[1]
    length = gcd(dx, dy)
    return [(p[0]+j*(dx//length), p[1]+j*(dy//length)) for j in range(length+1)]


def norm_height(p, q, z):
    return ((q[1]-p[1])*z[0] - (q[0]-p[0])*z[1]) // gcd(q[1]-p[1], q[0]-p[0])


def translated(points, anchor):
    return {(x-anchor[0], y-anchor[1]) for x, y in points}


def compare(actual, full, outer, b, allowed, big, left):
    missing = allowed-b
    holes = full-actual
    db = sum(1+interior(z, big) for z in missing)
    dc = sum(1+interior(z, outer) for z in holes)
    right = triangle_count(b, big)
    mixed = triangle_count(actual, outer)-left-right
    require(dc <= db and mixed > 0 and mixed*mixed >= 4*left*right)
    require((mixed*mixed == 4*left*right) == (not missing))
    return holes


def verify(poly, k, ell, counts):
    small, big, outer = (scale(poly, h) for h in (k, ell, k+ell))
    a, allowed, full = map(sites, (small, big, outer))
    left = triangle_count(a, small)
    full_rows = [(p, q, set(norm_height(p, q, z) for z in a)) for p, q in edges(poly)]
    finite_mesh = []
    for p, q, hs in full_rows:
        tallies = Counter(norm_height(p, q, z) for z in a)
        finite_mesh.append(min(tallies[j] for j in range(min(hs)+1, max(hs)+1)))
    choices = []
    if all(finite_mesh):
        choices.append(("normal rows", finite_mesh, a))
    if k >= 2:
        s = k//2
        tri = max(combinations(poly, 3), key=lambda t: abs(turn(*t)))
        c = tuple(s*sum(z[i] for z in tri) + (k-2*s)*poly[0][i] for i in range(2))
        anchors = {(c[0]-x, c[1]-y) for x, y in sites(scale(poly, s))}
        choices.append(("reflected anchors", [s*(len(edge_list(p,q))-1)
                                               for p,q in edges(poly)], anchors))
    for name, bounds, anchors in choices:
        require(anchors <= a)
        sampled = set()
        for (p, q), gap in zip(edges(big), bounds):
            edge = edge_list(p, q)
            sampled.update(edge[::gap])
            sampled.add(q)
        covered = add(a, sampled)
        outside = full-covered
        for anchor in anchors:
            require(translated(outside, anchor) <= allowed)
        border = {z for z in allowed if not interior(z, big)}
        for b in {frozenset(sampled), frozenset(allowed), frozenset(border),
                  frozenset(sampled | {z for z in allowed if (3*z[0]+z[1]) % 5 == 2})}:
            holes = compare(add(a, b), full, outer, b, allowed, big, left)
            require(all(interior(z, outer) for z in holes))
            for anchor in anchors:
                images = translated(holes, anchor)
                require(images <= allowed-b)
                for p, q in edges(poly):
                    top = ell*norm_height(p, q, p)
                    if any(norm_height(p, q, z) == top for z in images):
                        require(norm_height(p, q, anchor) ==
                                min(norm_height(p, q, w) for w in anchors))
            counts[name] += 1
            counts["mesh cases with interior holes"] += bool(holes)
            counts["mesh cases omitting boundary"] += bool(border-b)

    anchor = small[0]
    collar = set(big)
    for p, q in edges(poly):
        cutoff = (ell-k)*norm_height(p, q, p) + norm_height(p, q, anchor)
        collar.update(z for z in allowed if norm_height(p, q, z) > cutoff)
    for b in [collar, collar | {z for z in allowed if z[0] % 3 == 1}]:
        holes = compare(add(a, b), full, outer, b, allowed, big, left)
        require(translated(holes, anchor) <= allowed-b)
        for z in holes:
            image = (z[0]-anchor[0], z[1]-anchor[1])
            require(not interior(z, outer) or interior(image, big))
        counts["collars"] += 1


def verify_obstruction(ell):
    p = [(0,0), (1,0), (4,13)]
    b = {z for z in sites(scale(p, ell)) if not interior(z, scale(p, ell))}
    sums = add(sites(p), b)
    for i, beta in enumerate([(4,12,10), (10,4,12), (12,10,4)]):
        value = list(beta)
        value[(i+1) % 3] += 13*(ell-1)
        x, rem = divmod(value[1]+4*value[2], 13)
        require(not rem and sum(value) == 13*(ell+1))
        require(value[i] == 4 and (x, value[2]) not in sums)


def verify_sparse_example():
    p = [(0,0), (1,0), (4,13)]
    small, big, outer = (scale(p, h) for h in (4, 9, 13))
    a, all_b = sites(small), sites(big)
    boundary = set(big)
    for u, v in edges(big):
        boundary.update(edge_list(u, v)[::2])
    inside = {z for z in all_b if interior(z, big) and sum(z) % 47 == 3}
    b = boundary | inside
    c = add(a, b)
    holes = sites(outer)-c
    require((len(boundary), len(inside), len(holes)) == (15, 11, 5))
    require(all(interior(z, outer) for z in holes))
    require([triangle_count(x, y) for x, y in [(a,small), (b,big), (c,outer)]]
            == [208, 35, 2187])


def main():
    polygons = [[(0,0),(1,0),(0,1)], [(0,0),(1,0),(4,13)],
                [(0,0),(3,0),(1,2)], [(1,-2),(3,-1),(3,1),(0,2),(-1,0)],
                [(0,0),(1,0),(3,1),(4,3),(3,3),(1,2)], [(0,0),(2,1),(3,6),(1,5)]]
    counts = Counter()
    for p in polygons:
        poly = hull(p)
        require(len(poly) == len(p))
        for k, ell in [(1,2), (1,5), (2,3), (2,8), (3,5), (4,7)]:
            verify(poly, k, ell, counts)
    verify_sparse_example()
    for ell in range(1, 8):
        verify_obstruction(ell)
    require(all(counts[name] for name in ("collars", "normal rows", "reflected anchors",
                "mesh cases with interior holes", "mesh cases omitting boundary")))
    for name in sorted(counts):
        print(name, counts[name])
    print("determinant-13 obstruction for seven dilation factors")


if __name__ == "__main__":
    main()
