"""Replay homothetic-filled-interiors.md with exact lattice coordinates. Run with python3 -I."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_ray_triangles import add, edges, hull, sites, triangle_count, turn
from filled_homothetic_hulls import barycentric, interior, scale


def require(condition):
    if not condition:
        raise ValueError("exact check failed")


def point(tri, coefficients):
    return tuple(sum(a * v[i] for a, v in zip(coefficients, tri)) for i in range(2))


def expected_holes(poly, k, ell, a, b, both, b_edge):
    if len(poly) != 3:
        return set()
    if ell == 2*k:
        required = {point(poly, [0 if i == j else k for i in range(3)]) for j in range(3)}
        if a == set(scale(poly, k)) and not required.intersection(b):
            return {point(poly, (k, k, k))}
        return set()
    if not both or k < 2 or ell != k+1:
        return set()

    missing = set()
    for shift in range(3):
        tri = poly[shift:] + poly[:shift]
        opposite = tri[1:]
        length = gcd(opposite[1][0]-opposite[0][0], opposite[1][1]-opposite[0][1])
        if abs(turn(*tri)) != length:
            continue  # altitude > 1
        u_vertex, v_vertex = scale(opposite, k)
        if any(turn(u_vertex, v_vertex, z) == 0 and z not in (u_vertex, v_vertex)
               for z in a):
            continue
        if any(point(tri, beta) in b for beta in [(1,k,0), (1,0,k)]):
            continue
        if any(1 < barycentric(tri, z, ell)[1] < k for z in b_edge[shift] & b):
            continue
        if any(point(tri, (0,u,k+1-u)) in b and point(tri, (1,k-u,u-1)) in a
               for u in (1,k)):
            continue
        missing.add(point(tri, (1,k,k)))
    return missing


def profiles(corners, inside, boundary, rng, include_inside, exhaustive):
    fixed = set(corners) | (inside if include_inside else set())
    optional = sorted((boundary | inside)-fixed)
    if exhaustive:
        return [frozenset(fixed | set(extra)) for n in range(len(optional)+1)
                for extra in combinations(optional, n)]
    result = {frozenset(fixed), frozenset(fixed | set(optional))}
    result.update(frozenset(fixed | {z}) for z in optional)
    for _ in range(7):
        result.add(frozenset(fixed | {z for z in optional if rng.randrange(3) == 0}))
    return sorted(result, key=lambda p: (len(p), sorted(p)))


def check_shape(poly, k, ell, both, exhaustive, rng, counts):
    small, big, outer = [scale(poly, d) for d in (k, ell, k+ell)]
    a_all, b_all, c_all = map(sites, (small, big, outer))
    a_in = {z for z in a_all if interior(z, small)}
    b_in = {z for z in b_all if interior(z, big)}
    c_in = {z for z in c_all if interior(z, outer)}
    volume = sum(p[0]*q[1]-p[1]*q[0] for p, q in edges(poly))
    b_edge = [{z for z in b_all if turn(big[(j+1) % 3], big[(j+2) % 3], z) == 0}
              for j in range(3)] if len(poly) == 3 else []
    ap = profiles(small, a_in, a_all-a_in, rng, both, exhaustive)
    bp = profiles(big, b_in, b_all-b_in, rng, True, exhaustive)

    if exhaustive:
        pairs = product(ap, bp)
    else:
        # Includes each one-site perturbation separately on both sides, the filled pair,
        # and reproducibly selected simultaneous perturbations.
        pairs = [(a, bp[0]) for a in ap] + [(ap[0], b) for b in bp]
        pairs += [(ap[-1], bp[-1])] + [(rng.choice(ap), rng.choice(bp)) for _ in range(30)]
    for a, b in dict.fromkeys(pairs):
        c = add(a, b)
        holes = c_in-c
        require(holes == expected_holes(poly, k, ell, a, b, both, b_edge))
        a_boundary_loss = len(a_all - a_in - a)
        b_boundary_loss = len(b_all - b_in - b)
        c_boundary_loss = len(c_all - c_in - c)
        require(c_boundary_loss <= a_boundary_loss+b_boundary_loss)
        da = a_boundary_loss + 2*len(a_in-a)
        db = b_boundary_loss + 2*len(b_in-b)
        left, right = k*k*volume-da, ell*ell*volume-db
        actual = (k+ell)**2*volume-c_boundary_loss-2*len(holes)
        require(left == triangle_count(a, small) and right == triangle_count(b, big))
        if exhaustive:
            require(actual == triangle_count(c, outer))
        mixed = actual-left-right
        require(mixed > 0 and mixed*mixed >= 4*left*right)
        require((mixed*mixed == 4*left*right) == (da == 0 and db == 0))
        if k == 1 and ell == 2 and volume == 1 and holes:
            require((left, right, actual) == (1, 1, 7))
        elif holes:
            require(ell*ell*da+k*k*db > 2*k*ell*len(holes))
        counts["pairs with both interiors occupied" if both else "arbitrary smaller input"] += 1
        counts["three simultaneous holes"] += len(holes) == 3
        if holes:
            counts["pairs with genuine interior holes"] += 1
            if not both:
                counts["arbitrary-input center holes"] += 1


def main():
    rng = Random(78024)
    counts = Counter()
    polygons = [
        [(0,0),(1,0),(0,1)], [(0,0),(2,0),(0,1)], [(0,0),(3,0),(1,1)],
        [(1,-1),(3,0),(2,2)], [(0,0),(1,0),(2,5)],
        [(0,0),(2,0),(3,1),(0,1)], [(0,-1),(2,0),(1,2),(-1,1)],
        [(0,0),(3,0),(3,1),(1,2),(-1,1)],
    ]
    for idx, vertices in enumerate(polygons):
        poly = hull(vertices)
        require(len(poly) == len(vertices))
        for k, ell in [(1,2), (2,3), (2,4), (3,4), (3,5)]:
            check_shape(poly, k, ell, True, idx == 0 and (k,ell) == (2,3), rng, counts)
        for k, ell in [(1,2), (2,4), (2,5), (3,6)]:
            check_shape(poly, k, ell, False, False, rng, counts)
    require(counts["three simultaneous holes"] and counts["arbitrary-input center holes"])
    for key in sorted(counts):
        print(f"{key}: {counts[key]}")


if __name__ == "__main__":
    main()
